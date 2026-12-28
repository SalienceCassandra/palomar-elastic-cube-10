module
public import Stage
public import Chunks
public import Capacity
public import MaskOps

/-!
# Validation of packed partial boards

Each live bit represents one child. Check the occupied rows and then
compute availability in the unoccupied rows from the same set of rules.
All comparisons concern the first w bits of a block.
-/
@[expose] public section
namespace Bulk

def selectedOrFree (R : Rules) (n d live : Nat) (A : Nat → Nat) (r c : Nat) : Nat :=
  if r < d then A (r*n+c) else safe R (d*n) live A (r*n+c)

def rightOK (R : Rules) (n d : Nat) (b : Block) : Bool :=
  let live := 2^b.w - 1
  let A := fun t => b.L.getD t 0
  (List.range d).all (fun r =>
    let row := fun c => A (r*n+c)
    (exactlyTwo ((List.range n).map row) &&& live) == live &&
    (List.range n).all (fun c =>
      let v := row c &&& live
      (safe R (r*n) live A (r*n+c) &&& v) == v)) &&
  (masksOK n live (selectedOrFree R n d live A) &&& live) == live

private theorem selectedOrFree_ok {R : Rules} {n d live i : Nat} {A : Nat → Nat}
    (hi : live.testBit i = true) :
    (fun r c => (selectedOrFree R n d live A r c).testBit i = true) =
      openAt R n d (fun t => (A t).testBit i) := by
  funext r c
  apply propext
  unfold selectedOrFree openAt
  by_cases h : r < d
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact safe_ok hi

private theorem includes_bit {v m i : Nat} (e : (v &&& m) == m) (h : m.testBit i = true) :
    v.testBit i = true := by
  have he := congrArg (fun t : Nat => t.testBit i) (eq_of_beq e)
  simpa [Nat.testBit_and,h] using he

theorem right_ok {R : Rules} {n d : Nat} {b : Block} (h : rightOK R n d b = true) :
    ∀ i < b.w, Good R n d (fun t => (b.L.getD t 0).testBit i) := by
  intro i hi
  let live := 2^b.w-1
  have hl : live.testBit i = true := by simp [live, Nat.testBit_two_pow_sub_one, hi]
  obtain ⟨rows, room⟩ := (Bool.and_eq_true _ _).mp h
  constructor
  · intro r hr
    have he := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp rows r (List.mem_range.mpr hr))).1
    exact exactlyTwo_ok.mp (includes_bit he hl)
  · intro r hr c hc selected
    have legal := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp rows r (List.mem_range.mpr hr))).2
    have he := List.all_eq_true.mp legal c (List.mem_range.mpr hc)
    apply (safe_ok hl).mp
    apply includes_bit he
    rw [Nat.testBit_and, hl]
    exact (Bool.and_eq_true _ _).mpr ⟨selected,rfl⟩
  · have hr := (masksOK_ok hl).mp (includes_bit room hl)
    rw [selectedOrFree_ok hl] at hr
    exact hr

end Bulk
