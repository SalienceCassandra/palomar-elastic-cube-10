module
public import Forced
public import DualPack

/-!
# Linking stored dual masks to the three packed anchor planes
-/

@[expose] public section
namespace Bulk
open Finset ElasticCube

/-- The row-major board at the specified bit position. -/
def selectBoard (n lane : Nat) (X : Nat → Nat) : List Nat :=
  (List.range (n*n)).filter fun u => (X u).testBit lane

def selectAnchor (n i j k lane : Nat) (X Y Z : Nat → Nat) : Anchor :=
  ⟨i,j,k,selectBoard n lane X,selectBoard n lane Y,selectBoard n lane Z⟩

theorem selectAnchor_reads (n i j k lane : Nat) (X Y Z : Nat → Nat) :
    Reads n lane (selectAnchor n i j k lane X Y Z) X Y Z := by
  constructor <;> intro u hu <;> simp [selectAnchor,selectBoard,hu]

/-- Store the selector masks separately from the larger dual evaluation.
Every point is checked against its selector in the three-plane construction. -/
def selectionsOK (n i j k live : Nat) (X Y Z : Nat → Nat) (R : Rules)
    (F U : Nat → Nat) : Bool :=
  let A := forcedMask n i j k X Y Z
  (List.range (n*n*n)).all fun t =>
    (F t == A t) && (U t == optionalMask n i j k live R A t)

variable {n i j k lane live : Nat} {X Y Z F U : Nat → Nat} {R : Rules}
  {S : Finset Pt}

theorem maskSupport_congr {A B : Nat → Nat}
    (h : ∀ t < n*n*n, A t = B t) : maskSupport n A lane = maskSupport n B lane := by
  apply filter_congr
  intro t ht
  rw [h _ (mem_range.mp ht)]

theorem selections_sound
    (ok : selectionsOK n i j k live X Y Z R F U = true)
    (hr : ValidCuts n R) (hl : live.testBit lane = true)
    (hs : Admissible n S)
    (ha : (selectAnchor n i j k lane X Y Z).Realized n S) :
    maskSupport n F lane ⊆ S.image (idx n) ∧
    S.image (idx n) \ maskSupport n F lane ⊆ maskSupport n U lane := by
  simp only [selectionsOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ok
  rw [maskSupport_congr (fun t ht => (ok t ht).1),maskSupport_congr (fun t ht => (ok t ht).2)]
  have h := selectAnchor_reads n i j k lane X Y Z
  exact ⟨h.forced_subset hs ha,h.optional_subset hs ha hr hl⟩

theorem mono_bit {b m u : Nat} (hb : 0 < b) (hu : u < m) :
    (DualPack.mono b m).testBit (b*u) = true := by
  have h := DualPack.field_packed (b:=b) (f:=fun _ => 1)
    (fun _ _ => Nat.one_lt_two_pow hb.ne') hu
  rw [← DualPack.mono_eq hb] at h
  have hd : 2 ∣ 2^b := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact ⟨2^t, Nat.pow_succ'⟩
  rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.mod_mod_of_dvd _ hd]
  unfold DualPack.field at h
  rw [h]
  rfl

end Bulk
