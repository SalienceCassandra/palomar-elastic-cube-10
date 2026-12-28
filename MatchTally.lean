module
public import MatchCount
public import UpperCounts
public import MaskOps

/-! Exact matching counts from two occupied positions per line.
The only necessary assumption is that two positions exist. Otherwise
repeated choices would at worst increase the bound. -/
@[expose] public section
namespace Bulk
open Finset

abbrev PairId := Nat × Nat
abbrev MM := Nat → Nat

def rowMasks (n : Nat) (b : Block) (r t : Nat) : Nat :=
  b.L.getD (invRow n r*n+t) 0

def colMasks (n : Nat) (b : Block) (c t : Nat) : Nat :=
  b.L.getD (invRow n t*n+c) 0

def pairMask (M : MM) (p : PairId) : Nat := M p.1 &&& M p.2

/-- Most two-key classes are empty or very small. Remove their highest
bit one at a time, retaining the general population count as a fallback. -/
def sparsePop (level : Nat) : Nat → Nat → Nat
  | 0, x => pop level x
  | t+1, x =>
    if x == 0 then 0 else
    let i := x.log2
    if i < 2^level then sparsePop level t (x ^^^ (1 <<< i)) + 1 else pop level x

theorem sparsePop_eq (level t x : Nat) : sparsePop level t x = pop level x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [sparsePop]
    by_cases hx : x = 0
    · simp [hx,pop_all]
    rw [ite_eq_right (by simpa using hx)]
    dsimp only
    split
    · rename_i hl
      rw [ih,pop_all,pop_all]
      let W := (range (2^level)).filter fun i => (x ^^^ (1 <<< x.log2)).testBit i = true
      have no : x.log2 ∉ W := by
        simp [W,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.testBit_log2 hx]
      have he : ((range (2^level)).filter fun i => x.testBit i = true) = insert x.log2 W := by
        ext i
        by_cases h : x.log2 = i
        · subst i
          simp [hl,Nat.testBit_log2 hx]
        simp [W,h,Ne.symm h,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
      rw [he,card_insert_of_notMem no]
    · rfl

def freq (level live : Nat) (M N : MM) (p q : PairId) : Nat :=
  sparsePop level 40 (pairMask M p &&& pairMask N q &&& live)

def sumPair (n : Nat) (f : PairId → Nat) : Nat :=
  ((List.range n).map fun d => ((List.range d).map fun c => f (c,d)).sum).sum

def matchTally (n i j k level : Nat) (b : Block) : Nat :=
  let R := rowMasks n b
  let C := colMasks n b
  let live := (1 <<< b.w)-1
  let X := freq level live (R j) (C k)
  let Y := freq level live (R i) (C k)
  let Z := freq level live (R i) (C j)
  sumPair n fun p => sumPair n fun q =>
    let x := X p q
    if x == 0 then 0 else
      sumPair n fun r =>
        let y := Y p r
        if y == 0 then 0 else x * (y * Z q r)

def twoOn (n w : Nat) (M : MM) : Bool :=
  let mask := (1 <<< w)-1
  (two ((List.range n).map M) &&& mask) == mask

def tallyReady (n j k : Nat) (b : Block) : Bool :=
  twoOn n b.w (rowMasks n b j) && twoOn n b.w (colMasks n b k)

private theorem pair_sum_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

theorem sumPair_eq (n : Nat) (f : PairId → Nat) :
    sumPair n f = ∑ p ∈ pairs n, f p := by
  rw [sumPair,pair_sum_range,pairs,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [pair_sum_range]
  have hd' := mem_range.mp hd
  have he : (range n).filter (fun c => c < d) = range d := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  dsimp only
  rw [← sum_filter,he]

def active (w : Nat) (M N : MM) (p q : PairId) : Finset Nat :=
  (range w).filter fun u => (pairMask M p &&& pairMask N q).testBit u = true

variable {n i j k level w u : Nat} {M N : MM} {p q : PairId} {b : Block}

theorem active_mem :
    u ∈ active w M N p q ↔ u < w ∧
      (pairMask M p).testBit u = true ∧ (pairMask N q).testBit u = true := by
  simp [active, Nat.testBit_and]

theorem active_card (hw : w ≤ 2^level) (M N : MM) (p q : PairId) :
    (active w M N p q).card = freq level ((1 <<< w)-1) M N p q := by
  rw [freq, sparsePop_eq, pop_low_eq _ _ _ hw]
  rfl

theorem twoOn_exists (h : twoOn n w M = true) (hu : u < w) :
    ∃ p ∈ pairs n, (pairMask M p).testBit u = true := by
  have he := congrArg (fun z : Nat => z.testBit u) (eq_of_beq h)
  have ht : (two ((List.range n).map M)).testBit u = true := by
    simpa [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hu] using he
  obtain ⟨a,ha,c,hc,hac,h1,h2⟩ := pair_iff.mp (two_ok.mp ht)
  exact ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hc⟩,hac⟩,
    by simp [pairMask,Nat.testBit_and,h1,h2]⟩

theorem pairMask_transfer {v : Nat} (hp : p ∈ pairs n)
    (hl : ∀ t < n, (M t).testBit u = (N t).testBit v)
    (ha : (pairMask M p).testBit u = true) : (pairMask N p).testBit v = true := by
  obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [pairMask, Nat.testBit_and, hl _ (mem_range.mp hs), hl _ (mem_range.mp ht)] at ha
  rwa [pairMask,Nat.testBit_and]

abbrev PairTriple := PairId × PairId × PairId

def contexts (n : Nat) : Finset PairTriple := pairs n ×ˢ (pairs n ×ˢ pairs n)

def productClass (n i j k : Nat) (b : Block) (t : PairTriple) : Finset TripleId :=
  let R := rowMasks n b
  let C := colMasks n b
  active b.w (R j) (C k) t.1 t.2.1 ×ˢ
    (active b.w (R i) (C k) t.1 t.2.2 ×ˢ active b.w (R i) (C j) t.2.1 t.2.2)

theorem match_subset (ready : tallyReady n j k b = true) :
    matchesAt n i j k (fam [b]) ⊆ (contexts n).biUnion (productClass n i j k b) := by
  intro a ha
  obtain ⟨⟨hx,hy,hz⟩,hl⟩ := matchesAt_mem.mp ha
  have hw : (fam [b]).w = b.w := by simp [fam,width]
  rw [hw] at hx hy hz
  have l := links_iff.mp hl
  change ∀ t < n, rowAt [b] a.1 _ = rowAt [b] a.2.1 _ ∧
      rowAt [b] a.1 _ = rowAt [b] a.2.2 _ ∧ rowAt [b] a.2.1 _ = rowAt [b] a.2.2 _ at l
  rw [rowAt_head b [] hx, rowAt_head b [] hy, rowAt_head b [] hz] at l
  obtain ⟨hR,hC⟩ := (Bool.and_eq_true _ _).mp ready
  obtain ⟨p,hp,hpx⟩ := twoOn_exists hR hx
  obtain ⟨q,hq,hqx⟩ := twoOn_exists hC hx
  obtain ⟨r,hr,hry⟩ := twoOn_exists hC hy
  apply mem_biUnion.mpr
  refine ⟨(p,q,r),mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩,?_⟩
  apply mem_product.mpr
  refine ⟨active_mem.mpr ⟨hx,hpx,hqx⟩,mem_product.mpr
    ⟨active_mem.mpr ⟨hy,?_,hry⟩,active_mem.mpr ⟨hz,?_,?_⟩⟩⟩
  · exact pairMask_transfer hp (fun t ht => (l t ht).1) hpx
  · exact pairMask_transfer hq (fun t ht => (l t ht).2.1) hqx
  · exact pairMask_transfer hr (fun t ht => (l t ht).2.2) hry

theorem matchTally_eq (n i j k : Nat) (hw : b.w ≤ 2^level) :
    matchTally n i j k level b =
      ∑ t ∈ contexts n, (productClass n i j k b t).card := by
  simp only [matchTally, contexts, sum_product, sumPair_eq, productClass,card_product,
    active_card hw]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split
  · rename_i hx
    simp [eq_of_beq hx]
  · apply sum_congr rfl
    intro r _
    split
    · rename_i hy
      simp [eq_of_beq hy]
    · rfl

theorem matchTally_bound (i : Nat) (hw : b.w ≤ 2^level)
    (ready : tallyReady n j k b = true) :
    (matchesAt n i j k (fam [b])).card ≤ matchTally n i j k level b := by
  rw [matchTally_eq _ _ _ _ hw]
  exact (card_le_card (match_subset ready)).trans card_biUnion_le

end Bulk
