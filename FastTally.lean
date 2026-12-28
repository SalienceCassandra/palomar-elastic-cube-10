module
import all Init.Data.Nat.Power2.Basic
public import MatchTally
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiplication of packed class frequencies

Store the third intersection key in base 2^s, once in ascending order
and once in descending order. The middle digit of their product covers
every matching pair of keys. An explicit bound on the total low part
rules out losing any contribution to overflow. Only this inequality is
needed, so no assumption about the order or uniqueness of input data
enters the argument.
-/
@[expose] public section
namespace Bulk
open Finset
def off (n : Nat) (p : PairId) := p.1*n+p.2
def rowWord (n s : Nat) (rev : Bool) (f : PairId → Nat) : Nat :=
  sumPair n fun r => f r <<< (s*(if rev then n*n-off n r else off n r))
def checkWord (n s : Nat) (G : PairId → PairId → Nat) (rev : Bool) (T : List Nat) : Bool :=
  (List.range n).all fun d => (List.range d).all fun c =>
    T.getD (off n (c,d)) 0 == rowWord n s rev (G (c,d))
def fast (n s : Nat) (X : PairId → PairId → Nat) (Y Z : List Nat) : Nat :=
  sumPair n fun p => sumPair n fun q =>
    let x := X p q
    if x == 0 then 0 else
      x * (((Y.getD (off n p) 0 * Z.getD (off n q) 0) >>> (s*(n*n))) &&& ((1<<<s)-1))

variable {n i j k s w level : Nat} {b : Block} {f g : PairId → Nat}
  {p : PairId} {M N : MM}

theorem off_lt (hp : p ∈ pairs n) : off n p < n*n := by
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ElasticEnum.code_lt (mem_range.mp hu) (mem_range.mp hv)

theorem checkWord_ok {G : PairId → PairId → Nat} {rev : Bool} {T : List Nat}
    (h : checkWord n s G rev T = true) (hp : p ∈ pairs n) :
    T.getD (off n p) 0 = rowWord n s rev (G p) := by
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  have hd := mem_range.mp (mem_product.mp hu).2
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hd))
    _ (List.mem_range.mpr hv))

private theorem termBound {a d c x y : Nat} (hx : x ≤ w) (hy : y ≤ w) :
    ((x <<< (s*a)) * (y <<< (s*c))) % 2^(s*d+s) ≤ w*w*2^(s*d) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_mul_mul_comm, ← Nat.pow_add, ← Nat.mul_add]
  by_cases hl : a+c ≤ d
  · exact (Nat.mod_le _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul hx hy)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s hl)))
  · have hh : s*d+s ≤ s*(a+c) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left s (by omega)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hh) _)]
    exact Nat.zero_le _

theorem rowWord_dot (hf : ∀ p ∈ pairs n, f p ≤ w) (hg : ∀ p ∈ pairs n, g p ≤ w)
    (hs : (n*n)*(n*n)*(w*w) < 2^s) :
    (∑ p ∈ pairs n, f p * g p) ≤
      ((rowWord n s false f * rowWord n s true g) >>> (s*(n*n))) &&& ((1<<<s)-1) := by
  let d := n*n
  let W := pairs n ×ˢ pairs n
  let X := fun p => f p <<< (s*off n p)
  let Y := fun p => g p <<< (s*(d-off n p))
  let h := 2^(s*d+s)
  let prod := fun t : PairId × PairId => X t.1 * Y t.2
  have he : rowWord n s false f * rowWord n s true g = ∑ t ∈ W, prod t := by
    unfold rowWord W
    rw [sumPair_eq,sumPair_eq,sum_mul_sum,sum_product]
    rfl
  have card : (pairs n).card ≤ d := by
    apply le_trans (card_filter_le _ _)
    simp [d]
  have hsize : W.card ≤ d*d := by
    rw [show W = pairs n ×ˢ pairs n from rfl,card_product]
    exact Nat.mul_le_mul card card
  have hbound : (∑ t ∈ W, prod t % h) < h := by
    calc
      _ ≤ ∑ _ ∈ W, w*w*2^(s*d) := by
        apply sum_le_sum
        intro t ht
        exact termBound (hf _ (mem_product.mp ht).1) (hg _ (mem_product.mp ht).2)
      _ = W.card * (w*w) * 2^(s*d) := by simp [Nat.mul_assoc]
      _ ≤ d*d * (w*w) * 2^(s*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)
      _ < 2^s * 2^(s*d) := Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos _)
      _ = h := by rw [Nat.mul_comm, ← Nat.pow_add]
  rw [he,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rw [← Nat.mod_mul_right_div_self,← Nat.pow_add]
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  rw [sum_nat_mod _ h _,Nat.mod_eq_of_lt hbound]
  rw [show W = pairs n ×ˢ pairs n from rfl,sum_product,sum_mul]
  apply sum_le_sum
  intro p hp
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have heq : prod (p,p) = f p*g p*2^(s*d) := by
    dsimp only [prod,X,Y]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_mul_mul_comm, ← Nat.pow_add,
      ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt (off_lt hp))]
  have hc : w*w < 2^s := by
    have hd : 1 ≤ d*d := Nat.mul_pos (Nat.zero_lt_of_lt (off_lt hp)) (Nat.zero_lt_of_lt (off_lt hp))
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hd) hs
  have hb : prod (p,p) < h := by
    rw [heq]
    unfold h
    rw [Nat.pow_add,Nat.mul_comm (2^(s*d))]
    exact Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul (hf p hp) (hg p hp)).trans_lt hc) (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt hb,heq]

def quickCount (level : Nat) : Nat → Nat → Nat
  | 0,x => pop level x
  | t+1,x =>
    if x == 0 then 0 else
      let z := x &&& (x-1)
      let d := x ^^^ z
      if d != 0 && (d &&& (d-1) == 0) && decide (d < 1 <<< (1 <<< level)) then
        quickCount level t z + 1
      else pop level x
def quickFreq (level live : Nat) (X Y : MM) (p q : PairId) :=
  quickCount level 40 (pairMask X p &&& pairMask Y q &&& live)

theorem quickCount_eq (level t x : Nat) : quickCount level t x = pop level x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [quickCount]
    by_cases hx : x = 0
    · simp [hx,pop_all]
    rw [ite_eq_right (by simpa using hx)]
    dsimp only
    split
    · rename_i he
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
        Nat.one_shiftLeft] at he
      obtain ⟨⟨hne,hw⟩,hlimit⟩ := he
      obtain ⟨j,hj⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hne).mp hw
      rw [hj] at hlimit
      have hj' : j < 2^level :=
        Nat.lt_of_not_ge fun hh => hlimit.not_ge (Nat.pow_le_pow_right (by decide) hh)
      rw [ih,pop_all,pop_all]
      let W := (range (2^level)).filter fun i => (x &&& (x-1)).testBit i = true
      have ht : x.testBit j = true ∧ (x &&& (x-1)).testBit j = false := by
        have eq := congrArg (fun z : Nat => z.testBit j) hj
        cases h : x.testBit j <;> cases h' : (x-1).testBit j <;>
          simp [Nat.testBit_xor,Nat.testBit_and,h,h'] at eq ⊢
      have no : j ∉ W := fun hh => Bool.false_ne_true (ht.2.symm.trans (mem_filter.mp hh).2)
      have hh : ((range (2^level)).filter fun i => x.testBit i = true) = insert j W := by
        ext i
        by_cases h : j = i
        · subst i
          simp [ht.1,hj']
        have eq := congrArg (fun z : Nat => z.testBit i) hj
        have hc : x.testBit i = (x &&& (x-1)).testBit i := by
          cases h1 : x.testBit i <;> cases h2 : (x &&& (x-1)).testBit i <;>
            simp only [Nat.testBit_xor,Nat.testBit_two_pow,h1,h2,h,decide_false] at eq ⊢ <;> contradiction
        rw [mem_filter,mem_insert,or_iff_right (Ne.symm h),hc]
        unfold W
        rw [mem_filter]
      rw [hh,card_insert_of_notMem no]
    · rfl

theorem quickFreq_eq (level live : Nat) (M N : MM) (p q : PairId) :
    quickFreq level live M N p q = freq level live M N p q := by
  rw [quickFreq, freq, quickCount_eq, sparsePop_eq]

def matrix (n level : Nat) (b : Block) (i j : Nat) : PairId → PairId → Nat :=
  quickFreq level ((1 <<< b.w)-1) (rowMasks n b i) (colMasks n b j)

theorem matrix_eq (hw : b.w ≤ 2^level) (p q : PairId) :
    matrix n level b i j p q =
      (active b.w (rowMasks n b i) (colMasks n b j) p q).card := by
  rw [matrix,quickFreq_eq,active_card hw]

theorem matrix_le (hw : b.w ≤ 2^level) (p q : PairId) :
    matrix n level b i j p q ≤ b.w := by
  rw [matrix_eq hw]
  exact (card_filter_le _ _).trans (le_of_eq (card_range _))

theorem fast_bound {Y Z : List Nat}
    (hw : b.w ≤ 2^level) (hs : (n*n)*(n*n)*(b.w*b.w) < 2^s)
    (ready : tallyReady n j k b = true)
    (hy : checkWord n s (matrix n level b i k) false Y = true)
    (hz : checkWord n s (matrix n level b i j) true Z = true) :
    (matchesAt n i j k (fam [b])).card ≤ fast n s (matrix n level b j k) Y Z := by
  apply le_trans (matchTally_bound i hw ready)
  rw [matchTally_eq _ _ _ _ hw]
  simp only [contexts, sum_product, productClass,card_product,fast,sumPair_eq,
    ← matrix_eq hw]
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  rw [← mul_sum]
  split
  · rename_i hx
    simp [eq_of_beq hx]
  · rw [checkWord_ok hy hp,checkWord_ok hz hq]
    exact Nat.mul_le_mul_left _ (rowWord_dot (fun _ _ => matrix_le hw _ _)
      (fun _ _ => matrix_le hw _ _) hs)

end Bulk
