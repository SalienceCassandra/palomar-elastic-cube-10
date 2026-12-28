module
public import Anchor
public import MaskOps

/-!
# Packed forced and optional points at fixed heights

The rows of X, Y and Z are indexed by physical planar slot. At an
intersection one plane suffices because all three describe the same set.
An off-plane point can be removed when a listed pair of occupied sites
would form a forbidden triple with it. Missing pairs weaken the test.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset

def forcedMask (n i j k : Nat) (X Y Z : Nat → Nat) (t : Nat) : Nat :=
  let p := decode n t
  if p.x = i then X (slot n .X p) else
  if p.y = j then Y (slot n .Y p) else
  if p.z = k then Z (slot n .Z p) else 0

def optionalMask (n i j k live : Nat) (R : Rules) (A : Nat → Nat) (t : Nat) : Nat :=
  let p := decode n t
  if p.x = i ∨ p.y = j ∨ p.z = k then 0 else
    let bad := joined (fun z : Nat × Nat => A z.1 &&& A z.2) (R t)
    live ^^^ (live &&& bad)

def maskSupport (n : Nat) (A : Nat → Nat) (lane : Nat) : Finset Nat :=
  (range (n*n*n)).filter fun t => (A t).testBit lane = true

def ValidCuts (n : Nat) (R : Rules) : Prop :=
  ∀ t < n*n*n, ∀ z ∈ R t, z.1 < n*n*n ∧ z.2 < n*n*n ∧
    aligned (decode n z.1) (decode n z.2) (decode n t) = true

def cutsOK (n : Nat) (R : Rules) : Bool :=
  (List.range (n*n*n)).all fun t => (R t).all fun z =>
    decide (z.1 < n*n*n ∧ z.2 < n*n*n) &&
    aligned (decode n z.1) (decode n z.2) (decode n t)

theorem cutsOK_sound {n : Nat} {R : Rules} (h : cutsOK n R = true) : ValidCuts n R := by
  simpa [cutsOK, List.all_eq_true, ValidCuts, and_assoc] using h

/-- The selected lane of the three lookups agrees with an actual anchor. -/
structure Reads (n lane : Nat) (a : Anchor) (X Y Z : Nat → Nat) : Prop where
  x : ∀ u < n*n, (X u).testBit lane = true ↔ u ∈ a.x
  y : ∀ u < n*n, (Y u).testBit lane = true ↔ u ∈ a.y
  z : ∀ u < n*n, (Z u).testBit lane = true ↔ u ∈ a.z

variable {n lane live : Nat} {S : Finset Pt} {a : Anchor} {X Y Z : Nat → Nat} {R : Rules}

private theorem slot_on {p : Pt} {ax : Axis} {i : Nat}
    (hs : Admissible n S) (hp : Inside n p) (he : coord ax p = i) :
    slot n ax p ∈ plane n S ax i ↔ p ∈ S := by
  rw [plane_mem_iff hs, ← he, embed_slot hp]

theorem Reads.forced_iff (h : Reads n lane a X Y Z) (hs : Admissible n S)
    (ha : a.Realized n S) {p : Pt} (hp : Inside n p) :
    (forcedMask n a.i a.j a.k X Y Z (idx n p)).testBit lane = true ↔
      p ∈ S ∧ (p.x = a.i ∨ p.y = a.j ∨ p.z = a.k) := by
  simp only [forcedMask,decode_idx hp]
  by_cases hi : p.x = a.i
  · rw [ite_eq_left hi,h.x _ (slot_lt hp _),ha.hx,slot_on (ax:=.X) hs hp hi]
    simp [hi]
  rw [ite_eq_right hi]
  by_cases hj : p.y = a.j
  · rw [ite_eq_left hj,h.y _ (slot_lt hp _),ha.hy,slot_on (ax:=.Y) hs hp hj]
    simp [hj]
  rw [ite_eq_right hj]
  by_cases hk : p.z = a.k
  · rw [ite_eq_left hk,h.z _ (slot_lt hp _),ha.hz,slot_on (ax:=.Z) hs hp hk]
    simp [hk]
  simp [hi,hj,hk]

theorem inside_decode {t : Nat} (ht : t < n*n*n) : Inside n (decode n t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at ht)
  refine ⟨(Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)).mpr ?_,
    Nat.mod_lt _ hn,Nat.mod_lt _ hn⟩
  rwa [← Nat.mul_assoc]

theorem Reads.forced_subset (h : Reads n lane a X Y Z) (hs : Admissible n S)
    (ha : a.Realized n S) :
    maskSupport n (forcedMask n a.i a.j a.k X Y Z) lane ⊆ S.image (idx n) := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
  have hm := h.forced_iff hs ha (inside_decode (mem_range.mp h₁))
  rw [idx_decode] at hm
  exact mem_image.mpr ⟨decode n t,(hm.mp h₂).1,idx_decode _ _⟩

theorem optional_contains (hs : Admissible n S) (hr : ValidCuts n R)
    (hl : live.testBit lane = true) {A : Nat → Nat} {i j k : Nat}
    (hf : maskSupport n A lane ⊆ S.image (idx n)) {p : Pt} (hp : p ∈ S)
    (ho : ¬ (p.x = i ∨ p.y = j ∨ p.z = k)) :
    idx n p ∈ maskSupport n (optionalMask n i j k live R A) lane := by
  have ht := idx_lt (hs.1 _ hp)
  have member : ∀ u < n*n*n, (A u).testBit lane = true → decode n u ∈ S := by
    intro u hu he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (hf (mem_filter.mpr ⟨mem_range.mpr hu,he⟩))
    rwa [decode_idx (hs.1 _ hq)]
  refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
  simp only [optionalMask,decode_idx (hs.1 _ hp),ite_eq_right ho,Nat.testBit_xor,
    Nat.testBit_and,hl,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true, joined_ok]
  rintro ⟨z,hz,hbits⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr _ ht _ hz
  rw [decode_idx (hs.1 _ hp)] at h₃
  rw [Nat.testBit_and,Bool.and_eq_true] at hbits
  exact forbid hs.2 (member _ h₁ hbits.1) (member _ h₂ hbits.2) hp h₃

theorem Reads.optional_subset (h : Reads n lane a X Y Z) (hs : Admissible n S)
    (ha : a.Realized n S) (hr : ValidCuts n R) (hl : live.testBit lane = true) :
    let A := forcedMask n a.i a.j a.k X Y Z
    S.image (idx n) \ maskSupport n A lane ⊆
      maskSupport n (optionalMask n a.i a.j a.k live R A) lane := by
  dsimp only
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
  apply optional_contains hs hr hl (h.forced_subset hs ha) hp
  intro he
  exact h₂ (mem_filter.mpr ⟨mem_range.mpr (idx_lt (hs.1 _ hp)),
    (h.forced_iff hs ha (hs.1 _ hp)).mpr ⟨hp,he⟩⟩)

end Bulk
