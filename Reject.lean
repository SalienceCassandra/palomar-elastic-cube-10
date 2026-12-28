module
public import Seal

/-!
# Immediate rejection by collinear forced points

At fixed heights, a triple of lattice positions can refute many lanes
at once. Check the geometric witness once, intersect its three occupancy
masks and take the union over the witness list. A missing witness can
only leave a lane for a later check.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset

abbrev RejectList := List (Nat × Nat × Nat)

def validRejects (n : Nat) (R : RejectList) : Bool :=
  R.all fun z =>
    decide (z.1 < n*n*n ∧ z.2.1 < n*n*n ∧ z.2.2 < n*n*n) &&
    aligned (decode n z.1) (decode n z.2.1) (decode n z.2.2)

def rejected (_n : Nat) (R : RejectList) (F : Nat → Nat) : Nat :=
  joined (fun z => F z.1 &&& F z.2.1 &&& F z.2.2) R

variable {n l : Nat} {R : RejectList} {F : Nat → Nat} {S : Finset Pt}

theorem rejected_free (hs : Admissible n S) (valid : validRejects n R = true)
    (hf : maskSupport n F l ⊆ S.image (idx n)) :
    (rejected n R F).testBit l = false := by
  have mem : ∀ t < n*n*n, (F t).testBit l = true → decode n t ∈ S := by
    intro t ht ht'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hf (mem_filter.mpr ⟨mem_range.mpr ht,ht'⟩))
    rwa [decode_idx (hs.1 _ hp)]
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨z,hz,bits⟩ := joined_ok.mp h
  have witness := List.all_eq_true.mp valid z hz
  simp only [Bool.and_eq_true,decide_eq_true_eq] at witness
  simp only [Nat.testBit_and,Bool.and_eq_true] at bits
  exact forbid hs.2 (mem _ witness.1.1 bits.1.1)
    (mem _ witness.1.2.1 bits.1.2) (mem _ witness.1.2.2 bits.2) witness.2

theorem rejected_fixed {a : Anchor} {b : Block} (hs : Admissible n S)
    (ha : a.Realized n S)
    (read : Reads n l a (physical n b 0) (physical n b (n*n)) (physical n b (n*n+n*n)))
    (valid : validRejects n R = true) :
    (rejected n R (fixed n a.i a.j a.k b)).testBit l = false :=
  rejected_free hs valid (read.forced_subset hs ha)

end Bulk
