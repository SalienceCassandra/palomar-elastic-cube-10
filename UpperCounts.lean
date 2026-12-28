module

public import Stage
public import Chunks
public import Population

/-!
# Counting all one-row transitions across a packed table

The bit at lane i of a gate mask records whether that parent may accept
the chosen pair in the next row. Each block is counted independently,
discarding bits beyond its true width. A block need not be full. Counting
admissible transitions only needs an upper bound, so a gate may also mark
transitions that turn out to be impossible.
-/

@[expose] public section
namespace Bulk

open Finset

def fam (T : Table) : Family := ⟨width T, rowAt T⟩

abbrev GateMaker := Block → Nat → Nat → Nat

/-- Only pairs a < c occur. Each unordered pair occurs exactly once. -/
def blockTotal (n level : Nat) (b : Block) (f : GateMaker) : Nat :=
  let accept := f b
  let mask := (1 <<< b.w) - 1
  ((List.range n).map fun c =>
    ((List.range c).map fun a => pop level (accept a c &&& mask)).sum).sum

def total (n level : Nat) (T : Table) (f : GateMaker) : Nat :=
  (T.map fun b => blockTotal n level b f).sum

theorem total_nil (n level : Nat) (f : GateMaker) : total n level [] f = 0 := rfl

theorem total_cons (n level : Nat) (b : Block) (bs : Table) (f : GateMaker) :
    total n level (b::bs) f = blockTotal n level b f + total n level bs f := by
  simp [total]

theorem total_append (n level : Nat) (A B : Table) (f : GateMaker) :
    total n level (A ++ B) f = total n level A f + total n level B f := by
  simp [total]

/-- Interpret a mask-producing function as a gate on global lane numbers. -/
def packedGate (f : GateMaker) : Table → Gate
  | [], _, _ => false
  | b::bs, i, p =>
    if i < b.w then (f b p.1 p.2).testBit i
    else packedGate f bs (i-b.w) p

variable {n d level : Nat} {A B : Table} {R : Rules} {f : GateMaker}

theorem packedGate_valid
    (gate : ∀ b ∈ A, ValidGate R n d (fam [b])
      (fun i p => (f b p.1 p.2).testBit i)) :
    ValidGate R n d (fam A) (packedGate f A) := by
  induction A with
  | nil =>
    intro P hp i hi
    simp [fam,width] at hi
  | cons b bs ih =>
    intro P hp i hi eq a ha c hc hlt hrow
    change i < width (b::bs) at hi
    change Agree _ P (rowAt (b::bs) i) at eq
    rw [width_cons] at hi
    rw [packedGate]
    split
    · rename_i hl
      have hs : i < (fam [b]).w := by simpa [fam,width] using hl
      apply gate b List.mem_cons_self P hp i hs _ a ha c hc hlt hrow
      change Agree _ P (rowAt [b] i)
      rw [rowAt_head b bs hl] at eq
      rwa [rowAt_head b [] hl]
    · rename_i hl
      rw [rowAt_tail b bs (Nat.le_of_not_lt hl)] at eq
      exact ih (fun r hr => gate r (List.mem_cons_of_mem _ hr)) P hp (i-b.w)
        (show i-b.w < width bs by omega) eq a ha c hc hlt hrow

private theorem sumListRange (m : Nat) (g : Nat → Nat) :
    ((List.range m).map g).sum = ∑ a ∈ range m, g a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]
    simp

private theorem sumPairs (n : Nat) (g : Nat × Nat → Nat) :
    ∑ p ∈ pairs n, g p = ∑ c ∈ range n, ∑ a ∈ range c, g (a,c) := by
  rw [pairs, sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro c hc
  have hcn := mem_range.mp hc
  have he : (range n).filter (fun a => a < c) = range c := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  dsimp only
  rw [← sum_filter, he]

theorem blockTotal_eq (n level : Nat) (b : Block) (f : GateMaker) (hw : b.w ≤ 2^level) :
    blockTotal n level b f =
      ∑ p ∈ pairs n, ∑ i ∈ range b.w, if (f b p.1 p.2).testBit i then 1 else 0 := by
  unfold blockTotal
  dsimp only
  rw [sumPairs, sumListRange]
  apply sum_congr rfl
  intro c _
  rw [sumListRange]
  apply sum_congr rfl
  intro a _
  rw [pop_low_eq _ _ _ hw, ← sum_filter]
  simp

private theorem admitted_eq (n : Nat) (A : Family) (g : Gate) :
    (admitted n A g).card =
      ∑ i ∈ range A.w, ∑ p ∈ pairs n, if g i p then 1 else 0 := by
  rw [← sum_product (range A.w) (pairs n) (fun v => if g v.1 v.2 then 1 else 0),
    ← sum_filter]
  simp [admitted]

/-- The count is exact for the declared gate, including the final partial block. -/
theorem total_eq (sz : ∀ b ∈ A, b.w ≤ 2^level) :
    total n level A f = (admitted n (fam A) (packedGate f A)).card := by
  rw [admitted_eq]
  change _ = ∑ i ∈ range (width A), ∑ p ∈ pairs n, if packedGate f A i p then 1 else 0
  induction A with
  | nil => simp [total,width]
  | cons b bs ih =>
    rw [total_cons, blockTotal_eq _ _ _ _ (sz _ List.mem_cons_self),
      ih (fun r hr => sz r (List.mem_cons_of_mem _ hr)), width_cons, sum_range_add,
      sum_comm (s := pairs n) (t := range b.w)]
    apply congrArg₂ Nat.add
    · apply sum_congr rfl
      intro i hi
      simp only [packedGate, ite_eq_left (mem_range.mp hi)]
    · apply sum_congr rfl
      intro i _
      simp only [packedGate, Nat.not_lt_of_le (Nat.le_add_right b.w i), ↓reduceIte,
        Nat.add_sub_cancel_left]

/-- Exhaust the transition budget with distinct, individually valid children. -/
theorem advance_packed
    (cov : Covers R n d (fam A))
    (gate : ∀ b ∈ A, ValidGate R n d (fam [b]) (fun i p => (f b p.1 p.2).testBit i))
    (right : ∀ b ∈ B, ∀ i < b.w, Good R n (d+1) (fun t => (b.L.getD t 0).testBit i))
    (ord : ordered ((d+1)*n) B = true)
    (sz : ∀ b ∈ A, b.w ≤ 2^level)
    (budget : total n level A f ≤ width B) :
    Covers R n (d+1) (fam B) := by
  rw [total_eq sz] at budget
  exact advance cov (packedGate_valid gate)
    (allBlocks (P := Good R n (d+1)) right)
    (fun _ hi _ hj => ordered_ok ord hi hj) budget

end Bulk
