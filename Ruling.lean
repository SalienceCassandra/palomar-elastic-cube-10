module
public import Geometry

/-!
# Checking the geometric exclusion rules

The data are untrusted. For every designated target, check all supplied
pairs by a planar determinant over natural numbers. The proof below
translates the determinant back into the integer test used for real
collinearity. Independent checks of adjacent ranges can be combined.
-/

@[expose] public section
namespace Bulk
open ElasticCube

abbrev RuleLists := List (List (Nat × Nat))

def rulesOf (L : RuleLists) : Rules := fun t => L.getD t []

/-- Coplanar points with distinct projected positions and zero determinant. -/
def line2 (p q r : Pt) : Bool :=
  p.x == q.x && p.x == r.x &&
  (p.y != q.y || p.z != q.z) &&
  (p.y != r.y || p.z != r.z) &&
  (q.y != r.y || q.z != r.z) &&
  (p.y*q.z + q.y*r.z + r.y*p.z == p.y*r.z + q.y*p.z + r.y*q.z)

theorem line2_sound {p q r : Pt} (h : line2 p q r = true) :
    aligned p q r = true := by
  simp only [line2,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hqx,hrx⟩,hpq⟩,hpr⟩,hqr⟩,hdet⟩ := h
  have pq : p ≠ q := by rintro rfl; simp at hpq
  have pr : p ≠ r := by rintro rfl; simp at hpr
  have qr : q ≠ r := by rintro rfl; simp at hqr
  have he : (p.y : ℤ)*q.z + q.y*r.z + r.y*p.z =
      (p.y : ℤ)*r.z + q.y*p.z + r.y*q.z := by exact_mod_cast hdet
  have hcross : ((r.z : ℤ)-p.z)*((q.y : ℤ)-p.y) =
      ((r.y : ℤ)-p.y)*((q.z : ℤ)-p.z) := by
    linear_combination he
  simp only [aligned, delta, decide_eq_true_eq, ite_eq_right (not_not.mpr hqx)]
  by_cases hy : p.y = q.y
  · have hn : (q.z : ℤ) - p.z ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (hpq.resolve_left (not_not.mpr hy)).symm)
    simp [pq,pr,qr,← hqx,← hrx,ite_eq_right (not_not.mpr hy),hn,hcross.symm]
  · have hn : (q.y : ℤ) - p.y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hy))
    simp [pq,pr,qr,← hqx,← hrx,hy,hn,hcross]

def rulePoint (n u : Nat) := decode n (ElasticEnum.slot n u)

def ruleAt (n : Nat) (L : RuleLists) (t : Nat) : Bool :=
  (rulesOf L t).all fun z => line2 (rulePoint n z.1) (rulePoint n z.2) (rulePoint n t)

def rulesFrom (n : Nat) (L : RuleLists) (start len : Nat) : Bool :=
  (List.range len).all fun j => ruleAt n L (start+j)

def rulesOK (n : Nat) (L : RuleLists) : Bool := rulesFrom n L 0 (n*n)

theorem rulesFrom_append {n start a b : Nat} {L : RuleLists}
    (ha : rulesFrom n L start a = true)
    (hb : rulesFrom n L (start+a) b = true) :
    rulesFrom n L start (a+b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hlt := List.mem_range.mp hj
  by_cases hh : j < a
  · exact List.all_eq_true.mp ha j (List.mem_range.mpr hh)
  · have h := List.all_eq_true.mp hb (j-a) (List.mem_range.mpr (by omega))
    rwa [show start+a+(j-a) = start+j by omega] at h

theorem rulesOK_sound {n : Nat} {L : RuleLists} (h : rulesOK n L = true) :
    SoundRules n (rulesOf L) := by
  intro t ht z hz
  have ht' := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  rw [Nat.zero_add] at ht'
  exact line2_sound (List.all_eq_true.mp ht' z hz)

end Bulk
