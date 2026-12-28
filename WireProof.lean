module
public import Route
import Mathlib.Tactic.Ring
/-!
# Factoring the routing checks
The determinants are tested by equal sums of nonnegative products.
Evaluating these expressions directly on naturals keeps the kernel
check independent of signed arithmetic reduction. Splitting into ranges
lets each proof release temporary terms after checking one chunk.
-/
@[expose] public section
namespace Bulk
open ElasticCube

def zeroMinor (a b c u v w : Nat) : Bool :=
  (c*v + a*w + b*u == c*u + a*v + b*w)

theorem zeroMinor_ok {a b c u v w : Nat} (h : zeroMinor a b c u v w = true) :
    ((c : Int) - a) * ((v : Int) - u) = ((w : Int) - u) * ((b : Int) - a) := by
  have he := congrArg (fun x : Nat => (x : Int)) (eq_of_beq h)
  simp only [Nat.cast_add, Nat.cast_mul] at he
  rw [← sub_eq_zero, show ((c : Int)-a)*(v-u) - (w-(u:Int))*(b-(a:Int)) =
    (c*(v:Int) + a*w + b*u) - (c*u + a*v + b*w) by ring, he, sub_self]

def plainLine (p q r : Pt) : Bool :=
  decide (p ≠ q ∧ p ≠ r ∧ q ≠ r) &&
  (if p.x ≠ q.x then
    zeroMinor p.y q.y r.y p.x q.x r.x && zeroMinor p.z q.z r.z p.x q.x r.x
   else if p.y ≠ q.y then
    r.x == p.x && zeroMinor p.z q.z r.z p.y q.y r.y
   else r.x == p.x && r.y == p.y)

theorem plainLine_ok {p q r : Pt} (h : plainLine p q r = true) :
    aligned p q r = true := by
  simp only [plainLine,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hpq,hpr,hqr⟩,h⟩ := h
  unfold aligned delta
  apply decide_eq_true
  refine ⟨hpq,hpr,hqr,?_⟩
  by_cases hx : p.x ≠ q.x
  · simp only [ite_eq_left hx, Bool.and_eq_true] at h ⊢
    exact ⟨by omega, trivial, zeroMinor_ok h.1, zeroMinor_ok h.2⟩
  replace hx := not_ne_iff.mp hx
  by_cases hy : p.y ≠ q.y
  · simp only [ite_eq_right (not_not.mpr hx), ite_eq_left hy, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨by omega, by rw [h.1, hx]; simp, trivial, zeroMinor_ok h.2⟩
  replace hy := not_ne_iff.mp hy
  have hz : p.z ≠ q.z := by
    intro he
    exact hpq (by cases p; cases q; simp_all)
  simp only [ite_eq_right (not_not.mpr hx), ite_eq_right (not_not.mpr hy), Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨by omega, by rw [h.1, hx]; simp, by rw [h.2, hy]; simp, trivial⟩

def fastCuts (n : Nat) (R : Rules) (s a : Nat) : Bool :=
  (List.range a).all fun t => (R (s+t)).all fun z =>
    decide (z.1 < n*n*n ∧ z.2 < n*n*n) &&
    plainLine (decode n z.1) (decode n z.2) (decode n (s+t))

variable {R : Rules} {n s a b : Nat}

theorem fastCutsAppend (h₁ : fastCuts n R s a = true)
    (h₂ : fastCuts n R (s+a) b = true) : fastCuts n R s (a+b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hlt := List.mem_range.mp hj
  by_cases hh : j < a
  · exact List.all_eq_true.mp h₁ j (List.mem_range.mpr hh)
  · have h := List.all_eq_true.mp h₂ (j-a) (List.mem_range.mpr (by omega))
    rwa [show s+a+(j-a) = s+j by omega] at h

theorem fastCutsAll (h : fastCuts n R 0 (n*n*n) = true) : cutsOK n R = true := by
  simp only [fastCuts, cutsOK, List.all_eq_true, Nat.zero_add, Bool.and_eq_true] at h ⊢
  intro t ht z hz
  exact ⟨(h t ht z hz).1, plainLine_ok (h t ht z hz).2⟩

theorem wireAppend {B : Block} {P : List Switch} {X Y Z : Nat → Nat} {live : Nat}
    (h₁ : wire n B P X Y Z s a live = true)
    (h₂ : wire n B P X Y Z (s+a) b live = true) :
    wire n B P X Y Z s (a+b) live = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hlt := List.mem_range.mp hj
  by_cases hh : j < a
  · exact List.all_eq_true.mp h₁ j (List.mem_range.mpr hh)
  · have h := List.all_eq_true.mp h₂ (j-a) (List.mem_range.mpr (by omega))
    dsimp only at h
    rwa [show s+a+(j-a) = s+j by omega] at h


theorem fastCutsJoin {u v : Nat} (h₁ : fastCuts n R s a = true) (h₂ : fastCuts n R u b = true)
    (e₁ : s+a = u) (e₂ : a+b = v) : fastCuts n R s v = true := by
  subst u v
  exact fastCutsAppend h₁ h₂

theorem fastCutsDone {m : Nat} (h : fastCuts n R 0 m = true) (e : n*n*n = m) :
    cutsOK n R = true := by
  subst m
  exact fastCutsAll h

theorem wireJoin {B : Block} {P : List Switch} {X Y Z : Nat → Nat} {live u v : Nat}
    (h₁ : wire n B P X Y Z s a live = true)
    (h₂ : wire n B P X Y Z u b live = true)
    (e₁ : s+a = u) (e₂ : a+b = v) :
    wire n B P X Y Z s v live = true := by
  subst u v
  exact wireAppend h₁ h₂

end Bulk
