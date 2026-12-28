module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Ring

/-!
# Parallel natural-number arithmetic for dual certificates

Each lane occupies b consecutive bits. The most significant bit of each
lane is reserved during subtraction. The theorems below specify precisely
when the operations agree with independent scalar computations.
-/

@[expose] public section
namespace Bulk.DualPack

open Finset

/-- A scalar projection, used only in the mathematical specification. -/
def field (b x j : Nat) := x / 2^(b*j) % 2^b

def packed (b m : Nat) (f : Nat → Nat) := ∑ j ∈ range m, f j * 2^(b*j)

/-- One low bit in each of m lanes. -/
def mono (b m : Nat) := ((1 <<< (b*m)) - 1) / ((1 <<< b) - 1)

variable {b m x y j k D Q : Nat} {f g : Nat → Nat}

theorem packed_succ (b m : Nat) (f : Nat → Nat) :
    packed b (m+1) f = f 0 + 2^b * packed b m (fun j => f (j+1)) := by
  unfold packed
  rw [sum_range_succ', Nat.add_comm, mul_sum]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.zero_add, Nat.mul_succ, Nat.pow_add]
  apply congrArg (f 0 + ·)
  exact sum_congr rfl (fun _ _ => by ring)

theorem packed_congr (h : ∀ j < m, f j = g j) : packed b m f = packed b m g :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem packed_add (b m : Nat) (f g : Nat → Nat) :
    packed b m f + packed b m g = packed b m (fun j => f j + g j) := by
  simp only [packed, Nat.add_mul, sum_add_distrib]

theorem packed_scale (b m c : Nat) (f : Nat → Nat) :
    c * packed b m f = packed b m (fun j => c * f j) := by
  simp only [packed, mul_sum, Nat.mul_assoc]

theorem packed_sum {ι : Type*} (b m : Nat) (I : Finset ι) (A : ι → Nat → Nat) :
    ∑ i ∈ I, packed b m (A i) = packed b m (fun j => ∑ i ∈ I, A i j) := by
  simp only [packed, sum_mul]
  rw [sum_comm]

theorem packed_sub (h : ∀ j < m, g j ≤ f j) :
    packed b m f - packed b m g = packed b m (fun j => f j - g j) := by
  have he : packed b m (fun j => f j - g j) + packed b m g = packed b m f := by
    rw [packed_add]
    exact packed_congr (fun j hj => Nat.sub_add_cancel (h j hj))
  exact Nat.sub_eq_of_eq_add he.symm

theorem packed_lt (h : ∀ j < m, f j < 2^b) : packed b m f < 2^(b*m) := by
  induction m generalizing f with
  | zero => simp [packed]
  | succ m ih =>
    rw [packed_succ, Nat.mul_succ, Nat.pow_add]
    have hl := ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have hu := Nat.mul_le_mul_left (2^b) hl
    rw [Nat.mul_comm (2^(b*m))]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_succ] at hu
    omega

theorem field_packed (hf : ∀ j < m, f j < 2^b) (hj : j < m) :
    field b (packed b m f) j = f j := by
  induction m generalizing f j with
  | zero => omega
  | succ m ih =>
    rw [packed_succ]
    have h0 := hf 0 (by omega)
    cases j with
    | zero => simp only [field, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      unfold field
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(b*j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (f := fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)) (by omega)

theorem packed_field (h : x < 2^(b*m)) :
    packed b m (field b x) = x := by
  induction m generalizing x with
  | zero => simp [packed]; symm; simpa using h
  | succ m ih =>
    have he : (fun i => field b x (i+1)) = field b (x / 2^b) := by
      funext i
      simp only [field, Nat.mul_succ, Nat.pow_add, Nat.div_div_eq_div_mul]
      rw [Nat.mul_comm (2^(b*i))]
    rw [packed_succ, he, ih]
    · simpa [field] using Nat.mod_add_div x (2^b)
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), ← Nat.pow_add, ← Nat.mul_succ]
      exact h

theorem field_and (b x y j : Nat) :
    field b (x &&& y) j = (field b x j &&& field b y j) := by
  rw [field, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rfl

theorem packed_and (hf : ∀ j < m, f j < 2^b) (hg : ∀ j < m, g j < 2^b) :
    (packed b m f &&& packed b m g) = packed b m (fun j => f j &&& g j) := by
  have hx : (packed b m f &&& packed b m g) < 2^(b*m) :=
    lt_of_le_of_lt Nat.and_le_left (packed_lt hf)
  rw [← packed_field hx]
  apply packed_congr
  intro j hj
  rw [field_and, field_packed hf hj, field_packed hg hj]

theorem mono_eq (hb : 0 < b) : mono b m = packed b m (fun _ => 1) := by
  have hp : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have h : packed b m (fun _ => 1) * (2^b-1) + 1 = 2^(b*m) := by
    induction m with
    | zero => simp [packed]
    | succ m ih =>
      rw [packed_succ, Nat.mul_succ b m, Nat.pow_add, ← ih]
      let z := 2^b - 1
      have hz : 2^b = z + 1 := (Nat.sub_add_cancel hp.le).symm
      rw [hz, Nat.add_sub_cancel]
      ring
  rw [mono,Nat.one_shiftLeft,Nat.one_shiftLeft,← h,Nat.add_sub_cancel]
  exact Nat.div_eq_of_eq_mul_left (by omega) rfl

theorem broadcast (hb : 0 < b) (m c : Nat) :
    c * mono b m = packed b m (fun _ => c) := by
  rw [mono_eq hb, packed_scale]
  simp

/-- A word passing this test has no high garbage or oversized lanes. -/
def bounded (b m Q x : Nat) : Bool := (x &&& (Q * mono b m)) == x

theorem bounded_sound (hb : 0 < b) (hq : Q < 2^b) (h : bounded b m Q x = true) :
    x = packed b m (field b x) ∧ ∀ j < m, field b x j ≤ Q := by
  have he := eq_of_beq h
  change (x &&& (Q * mono b m)) = x at he
  rw [broadcast hb] at he
  constructor
  · apply Eq.symm
    apply packed_field
    exact lt_of_le_of_lt (he ▸ Nat.and_le_right : x ≤ packed b m (fun _ => Q))
      (packed_lt (fun _ _ => hq))
  intro j hj
  have e := congrArg (fun v => field b v j) he
  rw [field_and, field_packed (fun _ _ => hq) hj] at e
  exact e ▸ Nat.and_le_right

private theorem field_one (hb : 0 < b) (x j : Nat) :
    (field b x j &&& 1) = if x.testBit (b*j) then 1 else 0 := by
  have h : (field b x j &&& 1) = field b x j % 2 :=
    Nat.and_two_pow_sub_one_eq_mod _ 1
  have hd : 2 ∣ 2^b := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact ⟨2^u, Nat.pow_succ'⟩
  rw [h, field, Nat.mod_mod_of_dvd _ hd, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^(b*j)) with he | he <;> simp [he]

theorem indicators (hb : 0 < b) (m x : Nat) :
    (x &&& mono b m) = packed b m (fun j => if x.testBit (b*j) then 1 else 0) := by
  rw [mono_eq hb]
  have h1 : ∀ _j < m, 1 < 2^b := fun _ _ => Nat.one_lt_two_pow hb.ne'
  have hx : (x &&& packed b m (fun _ => 1)) < 2^(b*m) :=
    lt_of_le_of_lt Nat.and_le_right (packed_lt h1)
  rw [← packed_field hx]
  exact packed_congr (fun j hj => by rw [field_and, field_packed h1 hj, field_one hb])

/-- Expand a low-bit selector into a full field mask. -/
def select (b m selector x : Nat) : Nat :=
  x &&& (((1 <<< b)-1) * (selector &&& mono b m))

theorem select_packed (hb : 0 < b) (hf : ∀ j < m, f j < 2^b) (s : Nat) :
    select b m s (packed b m f) =
      packed b m (fun j => if s.testBit (b*j) then f j else 0) := by
  have hmask : ∀ j < m, (2^b-1) * (if s.testBit (b*j) then 1 else 0) < 2^b := by
    intro j _
    have := Nat.two_pow_pos b
    split <;> simp
  rw [select, Nat.one_shiftLeft, indicators hb, packed_scale, packed_and hf hmask]
  apply packed_congr
  intro j hj
  split <;> simp [*, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf j hj)]

private theorem highBit {a : Nat} (ha : a < 2^(k+1)) :
    (a &&& 2^k) = if 2^k ≤ a then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases he : k = i
  · subst i
    rw [Nat.pow_succ] at ha
    by_cases h : 2^k ≤ a
    · have hd : a / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa using h) (by omega)
      rw [ite_eq_left h, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq, hd]
      simp
    · rw [ite_eq_right h, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
      simp
  split <;> simp [he]

/-- One guard bit per lane, leaving k low bits for numerical values. -/
def guardWord (k m : Nat) := (1 <<< k) * mono (k+1) m

def guarded (k m x y : Nat) := guardWord k m + x - y

private theorem guarded_eq (_hf : ∀ j < m, f j < 2^k) (hg : ∀ j < m, g j < 2^k) :
    guarded k m (packed (k+1) m f) (packed (k+1) m g) =
      packed (k+1) m (fun j => 2^k + f j - g j) := by
  rw [guarded,guardWord,Nat.one_shiftLeft,broadcast (Nat.succ_pos _),packed_add]
  exact packed_sub (fun j hj => by have := hg j hj; omega)

private theorem guarded_bits (hf : ∀ j < m, f j < 2^k) (hg : ∀ j < m, g j < 2^k) :
    (guarded k m (packed (k+1) m f) (packed (k+1) m g) &&& guardWord k m) =
      2^k * packed (k+1) m (fun j => if g j ≤ f j then 1 else 0) := by
  have hk : 2^k < 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have ht : ∀ j < m, 2^k + f j - g j < 2^(k+1) :=
    fun j hj => by rw [Nat.pow_succ]; have := hf j hj; omega
  rw [guarded_eq hf hg,guardWord,Nat.one_shiftLeft,broadcast (Nat.succ_pos _),
    packed_and ht (fun _ _ => hk),packed_scale]
  apply packed_congr
  intro j hj
  rw [highBit (ht j hj)]
  split <;> split <;> simp <;> omega

/-- Independent natural-number subtraction, saturated at zero in every lane. -/
def subtract (k m x y : Nat) : Nat :=
  let r := guarded k m x y
  let ok := (r &&& guardWord k m) >>> k
  r &&& (((1 <<< k)-1) * ok)

theorem subtract_packed (hf : ∀ j < m, f j < 2^k) (hg : ∀ j < m, g j < 2^k) :
    subtract k m (packed (k+1) m f) (packed (k+1) m g) =
      packed (k+1) m (fun j => f j - g j) := by
  have ht : ∀ j < m, 2^k + f j - g j < 2^(k+1) :=
    fun j hj => by rw [Nat.pow_succ]; have := hf j hj; omega
  have hm : ∀ j < m, (2^k-1)*(if g j ≤ f j then 1 else 0) < 2^(k+1) := by
    intro j _
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    split <;> simp ; omega
  unfold subtract
  dsimp only
  rw [guarded_bits hf hg, guarded_eq hf hg, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.one_shiftLeft, packed_scale,
    packed_and ht hm]
  apply packed_congr
  intro j hj
  have h1 := hf j hj
  split
  · rename_i he
    rw [Nat.mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.add_sub_assoc he,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mul_zero, Nat.and_zero]
    omega

/-- All lanes satisfy a strict inequality exactly when no guard bit remains. -/
def strict (k m x y : Nat) : Bool :=
  (guarded k m x y &&& guardWord k m) == 0

theorem strict_sound (hf : ∀ j < m, f j < 2^k) (hg : ∀ j < m, g j < 2^k)
    (h : strict k m (packed (k+1) m f) (packed (k+1) m g) = true) :
    ∀ j < m, f j < g j := by
  rw [strict, guarded_bits hf hg, beq_iff_eq] at h
  have he := (Nat.mul_eq_zero.mp h).resolve_left (Nat.two_pow_pos k).ne'
  have hu : ∀ j < m, (if g j ≤ f j then 1 else 0) < 2^(k+1) := by
    intro j _
    have := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
    split <;> omega
  intro j hj
  have hj' := field_packed hu hj
  rw [he] at hj'
  by_contra! hge
  simp [field,hge] at hj'

end Bulk.DualPack
