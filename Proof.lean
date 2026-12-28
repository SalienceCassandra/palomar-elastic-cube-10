module

import all Init.Data.Nat.Power2.Basic
public import Compute
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace ElasticCube

/-- Real affine-line incidence, with r = p + t (q-p). -/
def OnLine (p q r : Pt) : Prop :=
  ∃ t : ℝ, (r.x : ℝ) - p.x = t * ((q.x : ℝ) - p.x) ∧
           (r.y : ℝ) - p.y = t * ((q.y : ℝ) - p.y) ∧
           (r.z : ℝ) - p.z = t * ((q.z : ℝ) - p.z)

def Inside (n : ℕ) (p : Pt) := p.x < n ∧ p.y < n ∧ p.z < n

def General (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ OnLine p q r

open Finset

def nextAxis : Axis → Axis
  | .X => .Y
  | .Y => .Z
  | .Z => .X

def slice (S : Finset Pt) (a : Axis) (i : ℕ) := S.filter fun p => coord a p = i

def full (n : ℕ) (S : Finset Pt) (a : Axis) :=
  (range n).filter (fun i => (slice S a i).card = 2*n)

def low (n : ℕ) (S : Finset Pt) (a : Axis) :=
  (range n).filter (fun i => (slice S a i).card < 2*n-1)

def Admissible (n : ℕ) (S : Finset Pt) := (∀ p ∈ S, Inside n p) ∧ General S

def Upper (n b : ℕ) := ∀ S : Finset Pt, Admissible n S → S.card ≤ b

theorem coord_lt {n : ℕ} {p : Pt} (a : Axis) (h : Inside n p) : coord a p < n := by
  cases a
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem cards {n : ℕ} {S : Finset Pt} (a : Axis)
    (h : ∀ p ∈ S, Inside n p) :
    S.card = ∑ i ∈ range n, (slice S a i).card := by
  exact card_eq_sum_card_fiberwise (f := coord a) (t := range n)
    (fun p hp => mem_range.mpr (coord_lt a (h p hp)))

private theorem line_from_axes (a : Axis) (p q r : Pt) (hne : p ≠ q)
    (hpq : coord a p = coord a q) (hpr : coord a p = coord a r)
    (hpq' : coord (nextAxis a) p = coord (nextAxis a) q)
    (hpr' : coord (nextAxis a) p = coord (nextAxis a) r) : OnLine p q r := by
  have ne : coord (nextAxis (nextAxis a)) q ≠ coord (nextAxis (nextAxis a)) p := by
    intro h
    apply hne
    cases p; cases q; cases a <;> simp_all [nextAxis, coord]
  let f := coord (nextAxis (nextAxis a))
  have nz : (f q : ℝ) - f p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  refine ⟨((f r : ℝ) - f p) / ((f q : ℝ) - f p), ?_⟩
  have h := div_mul_cancel₀ ((f r : ℝ) - f p) nz
  cases a <;> simp only [f, nextAxis, coord] at * <;>
    simp [← hpq, ← hpr, ← hpq', ← hpr', h]

theorem layer_cap {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    (a : Axis) (i : ℕ) : (slice S a i).card ≤ 2*n := by
  have hb : ∀ p ∈ slice S a i, Inside n p :=
    fun p hp => hs.1 p (mem_filter.mp hp).1
  rw [cards (nextAxis a) hb]
  calc
    _ ≤ ∑ _j ∈ range n, 2 := by
      apply sum_le_sum
      intro j _
      apply Nat.le_of_not_lt
      intro h
      obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp h
      simp only [slice, mem_filter] at hp hq hr
      exact hs.2 p hp.1.1 q hq.1.1 r hr.1.1 pq pr qr
        (line_from_axes a p q r pq (hp.1.2.trans hq.1.2.symm)
          (hp.1.2.trans hr.1.2.symm) (hp.2.trans hq.2.symm) (hp.2.trans hr.2.symm))
    _ = 2*n := by simp [Nat.mul_comm]

/-- One extra unit for each full plane, one unit lost for each plane below 2n−1. -/
theorem deficit {n : ℕ} {S : Finset Pt} (hs : Admissible n S) (a : Axis) :
    S.card + (low n S a).card ≤ n*(2*n-1) + (full n S a).card := by
  have hm : ∑ i ∈ range n, ((slice S a i).card +
      if (slice S a i).card < 2*n-1 then 1 else 0) ≤
      ∑ i ∈ range n, ((2*n-1) + if (slice S a i).card = 2*n then 1 else 0) := by
    apply sum_le_sum
    intro i _
    have := layer_cap hs a i
    split <;> split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← cards a hs.1, ← sum_filter, ← sum_filter] at hm
  simpa [low, full] using hm

private theorem ratio_eq {a b c : ℕ} {e d : ℤ} (hd : d ≠ 0)
    (h : ((c : ℤ)-a)*d = e*((b : ℤ)-a)) :
    (c : ℝ)-a = ((e : ℝ) / d) * ((b : ℝ)-a) := by
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hd : (d : ℝ) ≠ 0)]
  exact_mod_cast h

theorem forbid {S : Finset Pt} (g : General S) {p q r : Pt} (hp : p ∈ S)
    (hq : q ∈ S) (hr : r ∈ S) (h : aligned p q r = true) : False := by
  simp only [aligned, decide_eq_true_eq] at h
  obtain ⟨pq,pr,qr,hd,hx,hy,hz⟩ := h
  exact g _ hp _ hq _ hr pq pr qr ⟨_,ratio_eq hd hx,ratio_eq hd hy,ratio_eq hd hz⟩

end ElasticCube

/-! ## TripleLift -/

/-!
# A single reduction for the upper bound in the discrete cube

The excess over n(2n−1) forces a plane of size 2n normal to each axis.
In every direction, even counting at most two missing points per plane,
the total number missing must be less than n. A plane of size 2n has
two points on every one of its axis-parallel grid lines.
-/

namespace ElasticCube
open Finset

private theorem common_axes_collinear {a b : Axis} (hab : a ≠ b)
    {p q r : Pt} (hne : p ≠ q)
    (hpq : coord a p = coord a q) (hpr : coord a p = coord a r)
    (hpq' : coord b p = coord b q) (hpr' : coord b p = coord b r) :
    OnLine p q r := by
  obtain ⟨c, ha, hb⟩ : ∃ c : Axis, c ≠ a ∧ c ≠ b := by
    cases a <;> cases b <;>
      (solve | (refine ⟨.X, ?_⟩; simp)
             | (refine ⟨.Y, ?_⟩; simp)
             | (refine ⟨.Z, ?_⟩; simp))
  have hdiff : coord c q ≠ coord c p := by
    intro he
    apply hne
    cases p; cases q; cases a <;> cases b <;> cases c <;> simp_all [coord]
  have nz : (coord c q : ℝ) - coord c p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdiff)
  refine ⟨((coord c r : ℝ) - coord c p) / ((coord c q : ℝ) - coord c p), ?_⟩
  have h := div_mul_cancel₀ ((coord c r : ℝ) - coord c p) nz
  cases a <;> cases b <;> cases c <;> simp_all [coord]

/-- Any grid line specified by two distinct fixed coordinates holds at most two points. -/
theorem axis_line_cap {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    {a b : Axis} (hab : a ≠ b) (i j : ℕ) :
    (slice (slice S a i) b j).card ≤ 2 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp h
  simp only [slice, mem_filter] at hp hq hr
  exact hs.2 p hp.1.1 q hq.1.1 r hr.1.1 pq pr qr
    (common_axes_collinear hab pq (hp.1.2.trans hq.1.2.symm)
      (hp.1.2.trans hr.1.2.symm) (hp.2.trans hq.2.symm) (hp.2.trans hr.2.symm))

/-- Every crossing row or column of a full plane must attain the line bound. -/
theorem axis_line_eq_two {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    {a b : Axis} (hab : a ≠ b) {i j : ℕ} (hi : i ∈ full n S a) (hj : j < n) :
    (slice (slice S a i) b j).card = 2 := by
  have hb : ∀ p ∈ slice S a i, Inside n p :=
    fun p hp => hs.1 p (mem_filter.mp hp).1
  have he : ∑ k ∈ range n, (slice (slice S a i) b k).card = ∑ _ ∈ range n, 2 := by
    rw [← cards b hb, (mem_filter.mp hi).2]
    simp [Nat.mul_comm]
  exact (sum_eq_sum_iff_of_le (fun k _ => axis_line_cap hs hab i k)).mp he j
    (mem_range.mpr hj)

/-- The uncapped missing-point count does not depend on the slicing direction. -/
theorem missing_sum {n : ℕ} {S : Finset Pt} (hs : Admissible n S) (a : Axis) :
    (∑ i ∈ range n, (2*n - (slice S a i).card)) + S.card = n * (2*n) := by
  rw [cards a hs.1, ← sum_add_distrib]
  simp only [Nat.sub_add_cancel (layer_cap hs a _), sum_const, card_range, smul_eq_mul]

/-- The capped sum is a lower bound for the number of missing points. -/
theorem capped_missing_lt {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    (h : n*(2*n-1) < S.card) (a : Axis) :
    (∑ i ∈ range n, min 2 (2*n - (slice S a i).card)) < n := by
  have hu := missing_sum hs a
  rw [Nat.mul_sub, Nat.mul_one] at h
  refine lt_of_le_of_lt (sum_le_sum (fun i _ => min_le_right 2
    (2*n - (slice S a i).card))) ?_
  omega

/-- A counterexample supplies three full planes and a strict deficit budget. -/
theorem triple_lift {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    (h : n*(2*n-1) < S.card) :
    (∀ a, (full n S a).Nonempty) ∧
      ∀ a, (∑ i ∈ range n, min 2 (2*n - (slice S a i).card)) < n := by
  refine ⟨fun a => card_pos.mp ?_, capped_missing_lt hs h⟩
  have := deficit hs a
  omega

/-- A complete obstruction for one triple of full layers suffices. -/
theorem upper_of_triple_obstruction {n : ℕ}
    (obstruct : ∀ S : Finset Pt, Admissible n S →
      (∀ a, (full n S a).Nonempty) →
      ∃ a, n ≤ ∑ i ∈ range n, min 2 (2*n - (slice S a i).card)) :
    Upper n (n*(2*n-1)) := by
  intro S hs
  by_contra! h
  obtain ⟨ha,hc⟩ := triple_lift hs h
  obtain ⟨a,hle⟩ := obstruct S hs ha
  exact (hc a).not_ge hle

end ElasticCube

/-! ## Symmetry -/

/-!
# Normalizing three full planes in the discrete cube

Reflect each selected plane towards its nearer face. Rotations and a coordinate
transposition then put their indices in increasing order. Each step preserves
cardinality and general position over the reals.
-/

namespace ElasticCube
open Finset

/-- Preserve a full plane by mapping its points injectively into a target layer.
The layer cap supplies the reverse cardinality inequality. -/
private theorem move_cube {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    (f : Pt → Pt) (into : ∀ p, Inside n p → Inside n (f p))
    (inj : ∀ p q, Inside n p → Inside n q → f p = f q → p = q)
    (back : ∀ p q r, Inside n p → Inside n q → Inside n r →
      OnLine (f p) (f q) (f r) → OnLine p q r) :
    Admissible n (S.image f) ∧ (S.image f).card = S.card ∧
    ∀ {a b : Axis} {i j : ℕ}, i ∈ full n S a → j < n →
      (∀ p, coord a p = i → coord b (f p) = j) → j ∈ full n (S.image f) b := by
  have hi : Set.InjOn f ↑S := fun p hp q hq => inj p q (hs.1 p hp) (hs.1 q hq)
  have hd : Admissible n (S.image f) := by
    constructor
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact into p (hs.1 p hp)
    intro x hx y hy z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    intro pq pr qr hl
    exact hs.2 p hp q hq r hr (fun h => pq (congrArg f h))
      (fun h => pr (congrArg f h)) (fun h => qr (congrArg f h))
      (back p q r (hs.1 p hp) (hs.1 q hq) (hs.1 r hr) hl)
  refine ⟨hd, card_image_of_injOn hi, ?_⟩
  intro a b i j h hj hm
  refine mem_filter.mpr ⟨mem_range.mpr hj, le_antisymm (layer_cap hd b j) ?_⟩
  have hi' : Set.InjOn f ↑(slice S a i) := hi.mono (fun _ hp => (mem_filter.mp hp).1)
  rw [← (mem_filter.mp h).2, ← card_image_of_injOn hi']
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp, hm p he⟩

/-- A realizable ordered triple of full-layer indices for a set of size m. -/
private def Layers (n m i j k : ℕ) : Prop :=
  ∃ S : Finset Pt, Admissible n S ∧ S.card = m ∧
    i ∈ full n S .X ∧ j ∈ full n S .Y ∧ k ∈ full n S .Z

private theorem in_cube {n i : ℕ} {S : Finset Pt} {a : Axis}
    (h : i ∈ full n S a) : i < n := mem_range.mp (mem_filter.mp h).1

variable {n m i j k : ℕ}

private theorem Layers.rotate (h : Layers n m i j k) : Layers n m j k i := by
  obtain ⟨S,hs,hm,hx,hy,hz⟩ := h
  obtain ⟨hd,hc,ht⟩ := move_cube hs (fun p => ⟨p.y,p.z,p.x⟩)
    (fun _ hp => ⟨hp.2.1,hp.2.2,hp.1⟩)
    (by rintro ⟨x,y,z⟩ ⟨a,b,c⟩ _ _ he; simp_all only [Pt.mk.injEq])
    (by rintro _ _ _ _ _ _ ⟨t,ty,tz,tx⟩; exact ⟨t,tx,ty,tz⟩)
  exact ⟨_,hd,hc.trans hm,ht hy (in_cube hy) (fun _ e => e),
    ht hz (in_cube hz) (fun _ e => e),ht hx (in_cube hx) (fun _ e => e)⟩

private theorem Layers.swap (h : Layers n m i j k) : Layers n m j i k := by
  obtain ⟨S,hs,hm,hx,hy,hz⟩ := h
  obtain ⟨hd,hc,ht⟩ := move_cube hs (fun p => ⟨p.y,p.x,p.z⟩)
    (fun _ hp => ⟨hp.2.1,hp.1,hp.2.2⟩)
    (by rintro ⟨x,y,z⟩ ⟨a,b,c⟩ _ _ he; simp_all only [Pt.mk.injEq])
    (by rintro _ _ _ _ _ _ ⟨t,ty,tx,tz⟩; exact ⟨t,tx,ty,tz⟩)
  exact ⟨_,hd,hc.trans hm,ht hy (in_cube hy) (fun _ e => e),
    ht hx (in_cube hx) (fun _ e => e),ht hz (in_cube hz) (fun _ e => e)⟩

private theorem Layers.reflect (h : Layers n m i j k) : Layers n m (n-1-i) j k := by
  obtain ⟨S,hs,hm,hx,hy,hz⟩ := h
  have hi := in_cube hx
  obtain ⟨hd,hc,ht⟩ := move_cube hs (fun p => ⟨n-1-p.x,p.y,p.z⟩)
    (by
      intro p hp
      exact ⟨by dsimp; omega, hp.2⟩)
    (by
      rintro ⟨x,y,z⟩ ⟨a,b,c⟩ hp hq he
      simp only [Inside, Pt.mk.injEq] at hp hq he ⊢
      exact ⟨by omega, he.2⟩)
    (by
      rintro p q r hp hq hr ⟨t,tx,ty,tz⟩
      refine ⟨t, ?_, ty, tz⟩
      dsimp only at tx
      have hp' : p.x ≤ n-1 := Nat.le_sub_one_of_lt hp.1
      have hq' : q.x ≤ n-1 := Nat.le_sub_one_of_lt hq.1
      have hr' : r.x ≤ n-1 := Nat.le_sub_one_of_lt hr.1
      rw [Nat.cast_sub hp', Nat.cast_sub hq', Nat.cast_sub hr'] at tx
      linear_combination -tx)
  exact ⟨_,hd,hc.trans hm,ht hx (by omega) (fun _ e => congrArg (n-1-·) e),
    ht hy (in_cube hy) (fun _ e => e),ht hz (in_cube hz) (fun _ e => e)⟩

private theorem Layers.fold (h : Layers n m i j k) : Layers n m j k (min i (n-1-i)) := by
  rcases le_total i (n-1-i) with hle | hle
  · rw [min_eq_left hle]
    exact h.rotate
  rw [min_eq_right hle]
  exact h.reflect.rotate

private theorem Layers.insert (h : Layers n m i j k) (hij : i ≤ j)
    (hj : j+j < n) (hk : k+k < n) :
    ∃ u v w, Layers n m u v w ∧ u ≤ v ∧ v ≤ w ∧ w+w < n := by
  rcases le_total j k with hjk | hkj
  · exact ⟨i,j,k,h,hij,hjk,hk⟩
  rcases le_total i k with hik | hki
  · exact ⟨i,k,j,h.swap.rotate,hik,hkj,hj⟩
  exact ⟨k,i,j,h.rotate.rotate,hki,hij,hj⟩

/-- Normalize three selected full planes by cube symmetries. -/
theorem normalize {n : ℕ} {S : Finset Pt} (hs : Admissible n S)
    (ex : ∀ a, (full n S a).Nonempty) :
    ∃ T : Finset Pt, Admissible n T ∧ T.card = S.card ∧
      ∃ i ∈ full n T .X, ∃ j ∈ full n T .Y, ∃ k ∈ full n T .Z,
        i ≤ j ∧ j ≤ k ∧ k+k < n := by
  obtain ⟨i,hx⟩ := ex .X
  obtain ⟨j,hy⟩ := ex .Y
  obtain ⟨k,hz⟩ := ex .Z
  have h : Layers n S.card i j k := ⟨S,hs,rfl,hx,hy,hz⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (in_cube hx)
  have sorted : ∃ u v w, Layers n S.card u v w ∧ u ≤ v ∧ v ≤ w ∧ w+w < n := by
    rcases le_total (min i (n-1-i)) (min j (n-1-j)) with hij | hji
    · exact h.fold.fold.fold.insert hij (by omega) (by omega)
    exact h.fold.fold.fold.swap.insert hji (by omega) (by omega)
  obtain ⟨u,v,w,⟨T,ht,hc,hu,hv,hw⟩,hsort⟩ := sorted
  exact ⟨T,ht,hc,u,hu,v,hv,w,hw,hsort⟩

/-- It suffices to rule out the triples in the sorted lower half of the cube. -/
theorem upper_of_normalized_obstruction {n : ℕ}
    (obstruct : ∀ T : Finset Pt, Admissible n T →
      ∀ i ∈ full n T .X, ∀ j ∈ full n T .Y, ∀ k ∈ full n T .Z,
        i ≤ j → j ≤ k → k+k < n →
        ∃ a, n ≤ ∑ d ∈ range n, min 2 (2*n - (slice T a d).card)) :
    Upper n (n*(2*n-1)) := by
  intro S hs
  by_contra! h
  obtain ⟨T,ht,hcard,i,hx,j,hy,k,hz,hij,hjk,hk⟩ := normalize hs (triple_lift hs h).1
  obtain ⟨a,ha⟩ := obstruct T ht i hx j hy k hz hij hjk hk
  exact (capped_missing_lt ht (hcard.symm ▸ h) a).not_ge ha

end ElasticCube

/-! ## Ray -/

namespace ElasticCube

theorem decode_idx {n : ℕ} {p : Pt} (h : Inside n p) :
    decode n (idx n p) = p := by
  have hn := Nat.zero_lt_of_lt h.1
  have hs : idx n p / n = p.x * n + p.y := by
    unfold idx
    rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt h.2.2, Nat.add_zero]
  unfold decode
  rw [← Nat.div_div_eq_div_mul, hs, Nat.mul_comm p.x n,
      Nat.mul_add_div hn, Nat.div_eq_of_lt h.2.1, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt h.2.1]
  unfold idx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.2.2]

theorem idx_inj {n : ℕ} {p q : Pt} (hp : Inside n p) (hq : Inside n q)
    (he : idx n p = idx n q) : p = q := by
  have h := congrArg (decode n) he
  rwa [decode_idx hp, decode_idx hq] at h

private theorem rayWalk_safe {n : ℕ} {S : Finset Pt} (h : Admissible n S)
    {p q : Pt} (ha : p ∈ S) (hb : q ∈ S) {t : Pt} (ht : t ∈ S)
    (up dn : Pt) (k : ℕ) (a : Pt) :
    (rayWalk n p q up dn k a).testBit (idx n t) = false := by
  induction k generalizing a with
  | zero => simp [rayWalk]
  | succ k ih =>
    simp only [rayWalk]
    split
    · rename_i hr
      rw [Nat.testBit_or, ih, Bool.or_false]
      unfold rayBit
      split
      · rename_i hc
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false_iff_not]
        intro he
        have hi := idx_inj (n:=n) ⟨hr.2.1, hr.2.2.2.1, hr.2.2.2.2.2⟩ (h.1 t ht) he
        rw [hi] at hc
        exact forbid h.2 ha hb ht hc
      · simp
    · simp

theorem ray_safe {n : ℕ} {S : Finset Pt} (h : Admissible n S) {i j : ℕ}
    (hi : decode n i ∈ S) (hj : decode n j ∈ S)
    {p : Pt} (hp : p ∈ S) :
    (ray n i j).testBit (idx n p) = false := by
  unfold ray
  dsimp only
  split
  · simp
  · rw [Nat.testBit_or, rayWalk_safe h hi hj hp, rayWalk_safe h hi hj hp]
    rfl

end ElasticCube

/-! ## Plane -/

/-! Coordinate sections as sets of row-major positions. The flat projection
    retains both varying coordinates. On a common slice this preserves
    affine incidence and hence the soundness of the ray mask. -/

namespace ElasticCube

open Finset

theorem rowAxis_ne (a : Axis) : a ≠ rowAxis a := by cases a <;> simp [rowAxis]
theorem colAxis_ne (a : Axis) : a ≠ colAxis a := by cases a <;> simp [colAxis]

def plane (n : ℕ) (S : Finset Pt) (a : Axis) (i : ℕ) : Finset ℕ :=
  (slice S a i).image (slot n a)

theorem coord_embed (n : ℕ) (a : Axis) (i k : ℕ) :
    coord a (embed n a i k) = i := by cases a <;> rfl

theorem slot_embed (n : ℕ) (a : Axis) (i k : ℕ) :
    slot n a (embed n a i k) = k := by
  have he : k/n*n + k%n = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  cases a <;> exact he

variable {n : ℕ} {S : Finset Pt}

theorem row_slot {p : Pt} (hp : Inside n p) (a : Axis) :
    slot n a p / n = coord (rowAxis a) p := by
  have ht := coord_lt (colAxis a) hp
  rw [slot, Nat.mul_comm _ n, Nat.mul_add_div (Nat.zero_lt_of_lt ht),
    Nat.div_eq_of_lt ht, Nat.add_zero]

theorem col_slot {p : Pt} (hp : Inside n p) (a : Axis) :
    slot n a p % n = coord (colAxis a) p := by
  rw [slot, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (coord_lt (colAxis a) hp)]

theorem slot_lt {p : Pt} (hp : Inside n p) (a : Axis) : slot n a p < n * n := by
  apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hp.1)).mp
  rw [row_slot hp]
  exact coord_lt _ hp

theorem embed_slot {p : Pt} (hp : Inside n p) (a : Axis) :
    embed n a (coord a p) (slot n a p) = p := by
  cases a <;> simp [embed, row_slot hp, col_slot hp, rowAxis, colAxis, coord]

theorem embed_slice (h : Admissible n S) {a : Axis} {i : ℕ}
    {p : Pt} (hp : p ∈ slice S a i) : embed n a i (slot n a p) = p := by
  obtain ⟨hs, hcoord⟩ := mem_filter.mp hp
  rw [← hcoord, embed_slot (h.1 p hs)]

theorem embed_mem (h : Admissible n S) {a : Axis} {i k : ℕ}
    (hk : k ∈ plane n S a i) : embed n a i k ∈ S := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  rw [embed_slice h hp]
  exact (mem_filter.mp hp).1

theorem plane_mem_iff (h : Admissible n S) {a : Axis} {i k : ℕ} :
    k ∈ plane n S a i ↔ embed n a i k ∈ S := by
  refine ⟨embed_mem h, fun hk => ?_⟩
  exact mem_image.mpr ⟨embed n a i k, mem_filter.mpr ⟨hk, coord_embed _ _ _ _⟩,
    slot_embed _ _ _ _⟩

theorem slot_injOn (h : Admissible n S) (a : Axis) (i : ℕ) :
    Set.InjOn (slot n a) ↑(slice S a i) := by
  intro p hp q hq eq
  have he := congrArg (embed n a i) eq
  rwa [embed_slice h hp, embed_slice h hq] at he

theorem plane_card (h : Admissible n S) (a : Axis) (i : ℕ) :
    (plane n S a i).card = (slice S a i).card :=
  card_image_of_injOn (slot_injOn h a i)

theorem plane_lt (h : Admissible n S) {a : Axis} {i k : ℕ}
    (hk : k ∈ plane n S a i) : k < n*n := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  exact slot_lt (h.1 p (mem_filter.mp hp).1) _

theorem plane_row_card (h : Admissible n S) (a : Axis) (i j : ℕ) :
    ((plane n S a i).filter (fun k => k / n = j)).card =
    (slice (slice S a i) (rowAxis a) j).card := by
  unfold plane
  rw [filter_image]
  trans ((slice S a i).filter (fun p => slot n a p / n = j)).card
  · exact card_image_of_injOn (fun _ hp _ hq =>
      slot_injOn h a i (mem_filter.mp hp).1 (mem_filter.mp hq).1)
  · apply congrArg Finset.card
    exact filter_congr (fun p hp => by rw [row_slot (h.1 p (mem_filter.mp hp).1)])

theorem plane_col_card (h : Admissible n S) (a : Axis) (i j : ℕ) :
    ((plane n S a i).filter (fun k => k % n = j)).card =
    (slice (slice S a i) (colAxis a) j).card := by
  unfold plane
  rw [filter_image]
  trans ((slice S a i).filter (fun p => slot n a p % n = j)).card
  · exact card_image_of_injOn (fun _ hp _ hq =>
      slot_injOn h a i (mem_filter.mp hp).1 (mem_filter.mp hq).1)
  · apply congrArg Finset.card
    exact filter_congr (fun p hp => by rw [col_slot (h.1 p (mem_filter.mp hp).1)])

theorem plane_row_cap (h : Admissible n S) (a : Axis) (i j : ℕ) :
    ((plane n S a i).filter (fun k => k / n = j)).card ≤ 2 := by
  rw [plane_row_card h]
  exact axis_line_cap h (rowAxis_ne a) i j

theorem plane_col_cap (h : Admissible n S) (a : Axis) (i j : ℕ) :
    ((plane n S a i).filter (fun k => k % n = j)).card ≤ 2 := by
  rw [plane_col_card h]
  exact axis_line_cap h (colAxis_ne a) i j

theorem plane_row_eq_two (h : Admissible n S) {a : Axis} {i j : ℕ}
    (hi : i ∈ full n S a) (hj : j < n) :
    ((plane n S a i).filter (fun k => k / n = j)).card = 2 := by
  rw [plane_row_card h]
  exact axis_line_eq_two h (rowAxis_ne a) hi hj

theorem plane_col_eq_two (h : Admissible n S) {a : Axis} {i j : ℕ}
    (hi : i ∈ full n S a) (hj : j < n) :
    ((plane n S a i).filter (fun k => k % n = j)).card = 2 := by
  rw [plane_col_card h]
  exact axis_line_eq_two h (colAxis_ne a) hi hj

def flatPt (a : Axis) (p : Pt) : Pt := ⟨0, coord (rowAxis a) p, coord (colAxis a) p⟩

theorem flat_inside {p : Pt} (hp : Inside n p) (a : Axis) : Inside n (flatPt a p) :=
  ⟨Nat.zero_lt_of_lt hp.1,coord_lt _ hp,coord_lt _ hp⟩

theorem idx_flat (n : ℕ) (a : Axis) (p : Pt) :
    idx n (flatPt a p) = slot n a p := by simp [idx, flatPt, slot]

theorem decode_slot {p : Pt} (hp : Inside n p) (a : Axis) :
    decode n (slot n a p) = flatPt a p := by
  rw [← idx_flat, decode_idx (flat_inside hp a)]

theorem flat_admissible (h : Admissible n S) (a : Axis) (i : ℕ) :
    Admissible n ((slice S a i).image (flatPt a)) := by
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact flat_inside (h.1 q (mem_filter.mp hq).1) a
  intro p hp q hq r hr pq pr qr hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
  obtain ⟨su,au⟩ := mem_filter.mp hu
  obtain ⟨sv,av⟩ := mem_filter.mp hv
  obtain ⟨sw,aw⟩ := mem_filter.mp hw
  apply h.2 u su v sv w sw (fun he => pq (congrArg _ he))
    (fun he => pr (congrArg _ he)) (fun he => qr (congrArg _ he))
  obtain ⟨t,_,h1,h2⟩ := hf
  refine ⟨t,?_⟩
  cases a <;> simp only [flatPt,rowAxis,colAxis,coord] at h1 h2 au av aw <;>
    simp [au,av,aw,h1,h2]

theorem plane_safe (h : Admissible n S) {a : Axis} {i b c d : ℕ}
    (hb : b ∈ plane n S a i) (hc : c ∈ plane n S a i) (hd : d ∈ plane n S a i) :
    (ray n b c).testBit d = false := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
  have h1 : decode n (slot n a p) ∈ (slice S a i).image (flatPt a) := by
    rw [decode_slot (h.1 p (mem_filter.mp hp).1)]
    exact mem_image_of_mem _ hp
  have h2 : decode n (slot n a q) ∈ (slice S a i).image (flatPt a) := by
    rw [decode_slot (h.1 q (mem_filter.mp hq).1)]
    exact mem_image_of_mem _ hq
  rw [← idx_flat n a r]
  exact ray_safe (flat_admissible h a i) h1 h2 (mem_image_of_mem _ hr)

end ElasticCube

/-! ## Mask -/

namespace ElasticCube

theorem bits_test {L : List ℕ} {u : ℕ} : (bits L).testBit u = true ↔ u ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons i is ih =>
    simp [bits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, ih]
    rw [eq_comm (a:=i)]

theorem cut_test {a b u : ℕ} (ha : a.testBit u = true) (hb : b.testBit u = false) :
    (cut a b).testBit u = true := by
  simp [cut, Nat.testBit_xor, Nat.testBit_and, ha, hb]

theorem shadow_safe {ban : ℕ → ℕ → ℕ} {p x : ℕ} {L : List ℕ}
    (h : ∀ q ∈ L, (ban p q).testBit x = false) :
    (shadow ban p L).testBit x = false := by
  induction L with
  | nil => simp [shadow]
  | cons q qs ih =>
    rw [shadow, Nat.testBit_or, h q List.mem_cons_self,
      ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rfl

end ElasticCube

/-! ## Global -/

/-! Lift finite plane boards to a cube. Pairs of forced points forbid
additional sites. The mask for any cross-section can then be read back
in local coordinates. -/
namespace ElasticCube

variable {n : ℕ} {S : Finset Pt}

theorem mkRays_safe (h : Admissible n S) {i j : ℕ}
    (hi : decode n i ∈ S) (hj : decode n j ∈ S) {p : Pt} (hp : p ∈ S) :
    (mkRays n i j).testBit (idx n p) = false := by
  by_cases hi' : i < n*n*n
  · by_cases hj' : j < n*n*n
    · simpa [mkRays, readRays, rayTable, Array.getD, Array.getInternal, hi', hj'] using
        ray_safe h hi hj hp
    · simp [mkRays, readRays, rayTable, Array.getD, Array.getInternal, hi', hj']
  · simp [mkRays, readRays, rayTable, Array.getD, hi']

theorem cast_safe (h : Admissible n S) {a : Axis} {i : ℕ} {b : List ℕ}
    (hb : ∀ k ∈ b, k ∈ plane n S a i) :
    ∀ j ∈ cast n a i b, decode n j ∈ S := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  have hu := embed_mem h (hb k hk)
  rwa [decode_idx (h.1 _ hu)]

theorem cross_safe_of {ban : ℕ → ℕ → ℕ} {b c : List ℕ} {x : ℕ}
    (h : ∀ i ∈ b, ∀ j ∈ c, (ban i j).testBit x = false) :
    (cross ban b c).testBit x = false := by
  induction b with
  | nil => simp [cross]
  | cons p ps ih =>
    rw [cross, Nat.testBit_or, shadow_safe (h p List.mem_cons_self),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rfl

theorem cross_safe (h : Admissible n S) {b c : List ℕ}
    (hb : ∀ i ∈ b, decode n i ∈ S) (hc : ∀ j ∈ c, decode n j ∈ S) :
    ∀ p ∈ S, (cross (mkRays n) b c).testBit (idx n p) = false :=
  fun _ hp => cross_safe_of fun i hi j hj => mkRays_safe h (hb i hi) (hc j hj) hp

private theorem gather_safe {a : Axis} {i bad k m : ℕ} (hk : k < m)
    (hb : bad.testBit (idx n (embed n a i k)) = false) :
    (gather n a i bad m).testBit k = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [gather, Nat.testBit_or]
    by_cases he : k = m
    · subst k
      simp [hb, Nat.one_shiftLeft]
    · simp [ih (by omega)]

private theorem idx_x (n i k : ℕ) : idx n (embed n .X i k) = i*n*n + k := by
  simp only [idx,embed,Nat.add_mul,Nat.add_assoc]
  rw [Nat.mul_comm (k/n), Nat.div_add_mod]

theorem mkLayer_safe (h : Admissible n S) {a : Axis} {i : ℕ}
    {forced : List ℕ} {bad : ℕ}
    (hf : ∀ j ∈ forced, decode n j ∈ S)
    (hb : ∀ p ∈ S, bad.testBit (idx n p) = false) :
    (∀ k ∈ plane n S a i, (mkLayer n a i forced bad).1.testBit k = true) ∧
    (∀ k ∈ (mkLayer n a i forced bad).2, k ∈ plane n S a i) ∧
    (mkLayer n a i forced bad).2.Nodup := by
  refine ⟨?_, ?_, List.nodup_eraseDups⟩
  · intro k hk
    have hlt := plane_lt h hk
    have hs := hb _ (embed_mem h hk)
    cases a with
    | X =>
      apply cut_test
      · simp [Nat.testBit_two_pow_sub_one, hlt]
      · rw [Nat.testBit_shiftRight, ← idx_x]
        exact hs
    | Y => exact gather_safe hlt hs
    | Z => exact gather_safe hlt hs
  · intro k hk
    obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hk)
    dsimp only at he
    split at he
    · rename_i ha
      exact Finset.mem_image.mpr
        ⟨decode n j, Finset.mem_filter.mpr ⟨hf j hj, ha⟩, Option.some.inj he⟩
    · contradiction

end ElasticCube

/-! ## Full -/

/-!
# Testing for a possible full plane

Two slots known to be occupied give a short list of candidate boards.
Build this index once. Every other forced slot must also occur on the
board, and all of its occupied slots must lie in the availability mask.
-/
namespace ElasticCube

private theorem candidates_mem {n x y w : ℕ} {ws : List ℕ} (hw : w ∈ ws)
    (hx : x < n*n) (hy : y < n*n) (hwx : w.testBit x = true) (hwy : w.testBit y = true) :
    w ∈ candidates (fullIndex n ws) x y := by
  simp [candidates, fullIndex, Array.getD, Array.getInternal, hx, hy, hw, hwx, hwy]

private theorem fitsFull_ok {P : Finset ℕ} {b ws ps : List ℕ} {a : ℕ}
    (hw : bits b ∈ ws) (hb : ∀ u, u ∈ b ↔ u ∈ P)
    (ha : ∀ x ∈ P, a.testBit x = true) (hs : ∀ x ∈ ps, x ∈ P) :
    fitsFull a ps ws = true := by
  induction ws with
  | nil => simp at hw
  | cons w ws ih =>
    rw [fitsFull, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | h
    · left
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨List.all_eq_true.mpr fun x hx => bits_test.mpr ((hb x).mpr (hs x hx)), ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : (bits b).testBit i = true
      · rw [hi,ha i ((hb i).mp (bits_test.mp hi))]
        rfl
      · simp [hi]
    · exact Or.inr (ih h)

theorem mayFull_ok {n : ℕ} {B : List (List ℕ)} {P : Finset ℕ} {a : ℕ} {ps : List ℕ}
    (hp : ∀ x ∈ P, x < n*n) (hb : ∃ b ∈ B, ∀ u, u ∈ b ↔ u ∈ P)
    (ha : ∀ x ∈ P, a.testBit x = true) (hs : ∀ x ∈ ps, x ∈ P) :
    mayFull n B a ps = true := by
  obtain ⟨b,hb,hbp⟩ := hb
  have hw : bits b ∈ B.map bits := List.mem_map.mpr ⟨b,hb,rfl⟩
  unfold mayFull testFull
  split
  · rename_i x y rest
    have hx := hs x List.mem_cons_self
    have hy := hs y (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := bits_test.mpr ((hbp x).mpr hx)
    have h2 := bits_test.mpr ((hbp y).mpr hy)
    apply fitsFull_ok (candidates_mem hw (hp x hx) (hp y hy) h1 h2) hbp ha
    exact fun i hi => hs i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
  · exact fitsFull_ok hw hbp ha hs

end ElasticCube

/-! ## Near -/

/-!
Exhaust a partially occupied layer. At every node the witness set must be
contained in the availability mask. Remaining row and column capacities
are upper bounds. A positive answer may be inconclusive. A negative one
rules out *all* layers of the requested size.
-/
namespace ElasticCube
open Finset

theorem room_ok {a d : ℕ} {ms : List ℕ}
    (h : (ms.map (fun m => 2 - cap (a &&& m))).sum ≤ d) : room a ms d = true := by
  induction ms generalizing d with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have ht : ¬ d < 2 - cap (a &&& m) := by omega
    simp only [room, ite_eq_right ht]
    apply ih
    omega

theorem map_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem cap_ok {w : ℕ} {Q : Finset ℕ} (hc : Q.card ≤ 2)
    (hw : ∀ x ∈ Q, w.testBit x = true) : Q.card ≤ cap w := by
  unfold cap
  split
  · rename_i h
    have hz : w = 0 := by simpa using h
    have hem : Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa [hz] using hw x hx
    simp [hem]
  split
  · rename_i h
    have hz : w = 2^w.log2 := by simpa [bit1, Nat.shiftLeft_eq] using h
    have hx : ∀ x ∈ Q, w.log2 = x := by
      intro x hq
      have he := hw x hq
      rw [hz, Nat.testBit_two_pow, decide_eq_true_eq] at he
      exact he
    exact card_le_one.mpr fun x h y k => (hx x h).symm.trans (hx y k)
  · exact hc

theorem stripes_ok {n a : ℕ} {P : Finset ℕ} (f : ℕ → ℕ)
    (hp : ∀ x ∈ P, x < n*n) (hf : ∀ x ∈ P, f x < n)
    (hc : ∀ j, (P.filter (fun x => f x = j)).card ≤ 2)
    (ha : ∀ x ∈ P, a.testBit x = true)
    (ht : 2*n-1 ≤ P.card) : room a (stripes n f) 1 = true := by
  apply room_ok
  unfold stripes
  rw [List.map_map, map_range_sum]
  have hsum := card_eq_sum_card_fiberwise (s := P) (t := range n) (f := f)
    (fun x hx => mem_range.mpr (hf x hx))
  have ht' : (∑ j ∈ range n, (2 - (P.filter (fun x => f x = j)).card)) + P.card = 2*n := by
    rw [hsum, ← sum_add_distrib]
    simp [Nat.sub_add_cancel (hc _), Nat.mul_comm]
  apply le_trans _ (show (∑ j ∈ range n, (2 - (P.filter (fun x => f x = j)).card)) ≤ 1 by omega)
  apply sum_le_sum
  intro j _
  apply Nat.sub_le_sub_left
  apply cap_ok (hc j)
  intro x hx
  obtain ⟨hP,hj⟩ := mem_filter.mp hx
  rw [Nat.testBit_and, ha x hP, Bool.true_and]
  exact bits_test.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (hp x hP),decide_eq_true hj⟩)

/- The masks for sides 9 through 11 have at most 121 bits. Splitting
at bit 62 keeps both pieces in Lean's immediate integer representation.
None of the arguments requires a bound on the high part. -/
theorem capStep_eq (w : ℕ) : capStep w = cap w := by
  by_cases hw : w = 0
  · simp [hw, capStep, cap]
  have h : w.isPowerOfTwo ↔ w = 2 ^ w.log2 := by
    constructor
    · rintro ⟨k,hk⟩
      rw [hk, Nat.log2_two_pow]
    · exact fun e => ⟨_,e⟩
  simp [capStep,cap,hw,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hw,h,bit1,Nat.one_shiftLeft]

theorem cap_mul_le (x : ℕ) : cap (2^62 * x) ≤ cap x := by
  by_cases hx : x = 0
  · simp [hx,cap]
  by_cases hp : x = 2^x.log2
  · have he : cap x = 1 := by
      unfold cap
      rw [ite_eq_right (by simpa using hx), ite_eq_left (by simpa [bit1,Nat.one_shiftLeft] using hp)]
    rw [he, hp, ← Nat.pow_add]
    simp [cap,bit1,Nat.one_shiftLeft,Nat.log2_two_pow]
  · have he : cap x = 2 := by simp [cap,bit1,Nat.one_shiftLeft,hx,hp]
    rw [he]
    unfold cap
    split_ifs <;> decide

theorem pairLoss_le (w : ℕ) : pairLoss (lo w) (hi w) ≤ 2 - cap w := by
  have he : 2^62 * hi w + lo w = w := by
    rw [lo, hi, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.div_add_mod]
  simp only [pairLoss,beq_iff_eq,capStep_eq]
  split
  · rename_i hz
    rw [hz,Nat.add_zero] at he
    apply Nat.sub_le_sub_left
    have hv := cap_mul_le (hi w)
    rwa [he] at hv
  split
  · rename_i hz
    rw [hz,Nat.mul_zero,Nat.zero_add] at he
    rw [he]
  · exact Nat.zero_le _

theorem roomF_of_room (a d : ℕ) (ms : List ℕ) (h : room a ms d = true) :
    roomF (lo a) (hi a) (ms.map splitStripe) d = true := by
  have h' : ∀ d', d ≤ d' → roomF (lo a) (hi a) (ms.map splitStripe) d' = true := by
    induction ms generalizing d with
    | nil => intros; rfl
    | cons m ms ih =>
      intro d' hdd
      have hl : lo a &&& lo m = lo (a &&& m) := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [lo,Nat.testBit_and]
        cases a.testBit k <;> cases m.testBit k <;> simp
      have hh : hi a &&& hi m = hi (a &&& m) := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [hi,Nat.testBit_and,Nat.testBit_shiftRight]
      simp only [room] at h
      split at h
      · contradiction
      · rename_i hd
        have hh' := pairLoss_le (a &&& m)
        simp only [List.map_cons,roomF,splitStripe,hl,hh]
        rw [ite_eq_right (by omega)]
        exact ih _ h _ (by omega)
  exact h' d le_rfl

theorem search_ok {P : Finset ℕ} {rows cols : List ℕ} {ban : BanFn}
    (hb : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ P, (ban p q).testBit x = false)
    (hr : ∀ a : ℕ, (∀ x ∈ P, a.testBit x = true) →
      room a rows 1 = true ∧ room a cols 1 = true)
    (t used : ℕ) {a : ℕ} {ps : List ℕ} (ha : ∀ x ∈ P, a.testBit x = true)
    (hs : ∀ q ∈ ps, q ∈ P) : search (rows.map splitStripe) (cols.map splitStripe) ((rows.map splitStripe)++(cols.map splitStripe)) ban t a ps used = true := by
  induction t generalizing a ps used with
  | zero => rfl
  | succ t ih =>
    have H := hr a ha
    simp only [search, roomF_of_room _ _ _ H.1, roomF_of_room _ _ _ H.2, Bool.and_self, ite_true]
    split
    · rfl
    · let v := chooseLineF (lo (cut a used)) (hi (cut a used)) ((rows.map splitStripe)++(cols.map splitStripe)) 12 (cut a used).log2
      rw [Bool.or_eq_true]
      by_cases hv : v ∈ P
      · left
        apply ih
        · exact fun x hx => cut_test (ha x hx) (shadow_safe fun q hq => hb v hv q (hs q hq) x hx)
        · simpa using And.intro hv hs
      · right
        apply ih _ _ hs
        intro x hx
        apply cut_test (ha x hx)
        have hne : v ≠ x := by rintro rfl; contradiction
        simp [bit1, Nat.shiftLeft_eq, hne, v] 

theorem near_ok {n : ℕ} (hn : 0 < n) {S : Finset Pt} (h : Admissible n S)
    {ax : Axis} {i a : ℕ} {ps : List ℕ} {ban : BanFn}
    (hb : ∀ p ∈ plane n S ax i, ∀ q ∈ plane n S ax i, ∀ x ∈ plane n S ax i,
      (ban p q).testBit x = false)
    (ht : 2*n-1 ≤ (slice S ax i).card)
    (ha : ∀ x ∈ plane n S ax i, a.testBit x = true)
    (hs : ∀ q ∈ ps, q ∈ plane n S ax i) : near n ban a ps = true := by
  rw [← plane_card h] at ht
  apply search_ok hb _ _ _ ha hs
  intro w hw
  have hp : ∀ x ∈ plane n S ax i, x < n*n := fun _ hx => plane_lt h hx
  exact ⟨stripes_ok (· / n) hp (fun x hx => (Nat.div_lt_iff_lt_mul hn).mpr (hp x hx))
            (plane_row_cap h ax i) hw ht,
         stripes_ok (· % n) hp (fun x _ => Nat.mod_lt x hn) (plane_col_cap h ax i) hw ht⟩
end ElasticCube

/-! ## Score -/

/-!
For each layer, charge one missing point if no full board can fit.
Charge a second only after the near-completion search has failed.
Testing the most constrained layers first can settle a triple early.
-/
namespace ElasticCube
open Finset

def Covers (n : ℕ) (B : List (List ℕ)) (S : Finset Pt) : Prop :=
  ∀ a i, i ∈ full n S a → ∃ b ∈ B, ∀ u, u ∈ b ↔ u ∈ plane n S a i

theorem enough_ok {test : Fit} {l : List Probe} {d : ℕ} (h : enough test l d = true) :
    d ≤ (l.map (extra test)).sum := by
  induction l generalizing d with
  | nil => simpa [enough] using h
  | cons p ps ih =>
    simp only [enough, beq_iff_eq] at h
    simp only [List.map_cons, List.sum_cons]
    split at h
    · omega
    · have := ih h
      omega

theorem checkAxis_ok {n : ℕ} (hn : 0 < n) {S : Finset Pt} (h : Admissible n S)
    {B : List (List ℕ)} (hc : Covers n B S) {forced : List ℕ} {bad : ℕ} {ax : Axis}
    (hf : ∀ j ∈ forced, decode n j ∈ S)
    (hb : ∀ p ∈ S, bad.testBit (idx n p) = false)
    (ok : checkAxis n (mayFull n B) (near n (mkRays n)) forced bad ax = true) :
    n ≤ ∑ i ∈ range n, min 2 (2*n - (slice S ax i).card) := by
  let test := near n (mkRays n)
  let probe := inspect n (mayFull n B) ax forced bad
  let l := (List.range n).map probe
  have sum := enough_ok ok
  have perm := List.mergeSort_perm l (fun p q => decide (p.cost ≤ q.cost))
  change n - (l.map Probe.base).sum ≤
    ((l.mergeSort (fun p q => decide (p.cost ≤ q.cost))).map (extra test)).sum at sum
  rw [(perm.map (extra test)).sum_eq] at sum
  have whole : n ≤ (l.map (fun p => p.base + extra test p)).sum := by
    rw [List.sum_map_add]
    omega
  apply le_trans whole
  unfold l
  rw [List.map_map, map_range_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hs,_⟩ := mkLayer_safe (a:=ax) (i:=i) h hf hb
  have capi := layer_cap h ax i
  have nearH : 2*n-1 ≤ (slice S ax i).card →
      test (mkLayer n ax i forced bad).1 (mkLayer n ax i forced bad).2 = true := by
    intro hh
    apply near_ok hn h _ hh ha hs
    intro p ph q qh x xh
    have pf := flat_admissible h ax i
    have f : ∀ u ∈ plane n S ax i, decode n u ∈ (slice S ax i).image (flatPt ax) := by
      intro u hu
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
      rw [decode_slot (h.1 _ (mem_filter.mp hr).1)]
      exact mem_image_of_mem _ hr
    have hp := mkRays_safe pf (f _ ph) (f _ qh) (f _ xh)
    obtain ⟨r,hr,rfl⟩ := mem_image.mp xh
    rwa [decode_slot (h.1 _ (mem_filter.mp hr).1), idx_flat] at hp
  have fullH : (slice S ax i).card = 2*n →
      mayFull n B (mkLayer n ax i forced bad).1 (mkLayer n ax i forced bad).2 = true := by
    intro hh
    exact mayFull_ok (fun _ hx => plane_lt h hx) (hc ax i (mem_filter.mpr ⟨hi,hh⟩)) ha hs
  change (probe i).base + extra test (probe i) ≤ _
  unfold probe inspect
  dsimp only
  split
  · simp [extra]
  · rename_i hno
    have hnfull := mt fullH hno
    simp only [extra, show (1 == (0:ℕ)) = false from rfl, Bool.false_or]
    split
    · omega
    · rename_i hnnear
      have := mt nearH hnnear
      omega
end ElasticCube

/-! ## Join -/

/-!
# Matching three full planes

For height triple i,j,k, a board in the X-plane fixes the row of the Y-board
at i and the row of the Z-board at i. The Y-board also fixes the column of
the Z-board at j. Two hash tables restrict the search to these matches.
The proof only needs that each genuine triple is visited. It tolerates both
repeated boards and arbitrary orderings of their local slots.
-/

namespace ElasticCube

private theorem pack_spec {f : ℕ → ℕ} {xs : List ℕ} {k : ℕ} :
    (pack f xs).testBit k = true ↔ ∃ u ∈ xs, f u = k := by
  induction xs with
  | nil => simp [pack]
  | cons u xs ih =>
    change ((pack f xs) ||| (1 <<< f u)).testBit k = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih]
    simp [or_comm]

private theorem key_spec {n r w t : ℕ} :
    (lineKey n r w).testBit t = true ↔ w.testBit (r*n+t) = true ∧ t < n := by
  simp only [lineKey, Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]

private theorem key_eq {n r t a b : ℕ} (ht : t < n) (hb : b < n) :
    a*n+b = r*n+t ↔ a = r ∧ b = t := by
  constructor
  · intro h
    have hd := congrArg (fun u => u/n) h
    have hm := congrArg (fun u => u%n) h
    simp only [Nat.mul_comm _ n, Nat.mul_add_div (Nat.zero_lt_of_lt ht),
      Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hb, Nat.add_zero] at hd
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hb] at hm
    exact ⟨hd,hm⟩
  rintro ⟨rfl,rfl⟩
  rfl

variable {n i j k : ℕ} {T : Finset Pt} {x y z : List ℕ}

private theorem row_spec (hs : Admissible n T) {a : Axis}
    (hx : ∀ u, u ∈ x ↔ u ∈ plane n T a i) (r t : ℕ) :
    (lineKey n r (markBoard n x).rows).testBit t = true ↔
      ∃ p ∈ T, coord a p = i ∧ coord (rowAxis a) p = r ∧ coord (colAxis a) p = t := by
  rw [key_spec]
  simp only [markBoard, pack_spec, hx, id_eq]
  constructor
  · rintro ⟨⟨u,hu,he⟩,ht⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hp
    exact ⟨p,hp,ha,(key_eq ht (coord_lt _ (hs.1 p hp))).mp he⟩
  rintro ⟨p,hp,ha,hr,hc⟩
  refine ⟨⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩,?_⟩,?_⟩
  · rw [slot, hr, hc]
  · rw [← hc]
    exact coord_lt _ (hs.1 p hp)

private theorem col_spec (hs : Admissible n T) {a : Axis}
    (hx : ∀ u, u ∈ x ↔ u ∈ plane n T a i) (r t : ℕ) :
    (lineKey n r (markBoard n x).cols).testBit t = true ↔
      ∃ p ∈ T, coord a p = i ∧ coord (colAxis a) p = r ∧ coord (rowAxis a) p = t := by
  rw [key_spec]
  simp only [markBoard, pack_spec, hx]
  constructor
  · rintro ⟨⟨u,hu,he⟩,ht⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hp
    rw [transposeSlot, col_slot (hs.1 p hp), row_slot (hs.1 p hp)] at he
    exact ⟨p,hp,ha,(key_eq ht (coord_lt _ (hs.1 p hp))).mp he⟩
  rintro ⟨p,hp,ha,hr,hc⟩
  refine ⟨⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,ha⟩,rfl⟩,?_⟩,?_⟩
  · rw [transposeSlot, col_slot (hs.1 p hp), row_slot (hs.1 p hp), hr, hc]
  · rw [← hc]
    exact coord_lt _ (hs.1 p hp)

private theorem shared_keys (hs : Admissible n T)
    (hx : ∀ u, u ∈ x ↔ u ∈ plane n T .X i)
    (hy : ∀ u, u ∈ y ↔ u ∈ plane n T .Y j)
    (hz : ∀ u, u ∈ z ↔ u ∈ plane n T .Z k) :
    lineKey n j (markBoard n x).rows = lineKey n i (markBoard n y).rows ∧
    lineKey n k (markBoard n x).cols = lineKey n i (markBoard n z).rows ∧
    lineKey n k (markBoard n y).cols = lineKey n j (markBoard n z).cols := by
  refine ⟨Nat.eq_of_testBit_eq (fun t => Bool.eq_iff_iff.mpr ?_),
    Nat.eq_of_testBit_eq (fun t => Bool.eq_iff_iff.mpr ?_),
    Nat.eq_of_testBit_eq (fun t => Bool.eq_iff_iff.mpr ?_)⟩
  · rw [row_spec hs hx, row_spec hs hy]
    simp only [rowAxis, colAxis, coord, and_left_comm, and_comm, and_assoc]
  · rw [col_spec hs hx, row_spec hs hz]
    simp only [rowAxis, colAxis, coord, and_comm, and_assoc]
  · rw [col_spec hs hy, col_spec hs hz]
    simp only [rowAxis, colAxis, coord, and_left_comm, and_comm, and_assoc]

private theorem index_contains {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (key : MarkedBoard → α) {B : List MarkedBoard} {x : MarkedBoard} (hx : x ∈ B) :
    x ∈ (boardIndex key B).getD (key x) [] := by
  suffices h : ∀ M : BoardIndex α, x ∈ B ∨ x ∈ M.getD (key x) [] →
      x ∈ (B.foldl (fun M b => M.insert (key b) (b :: M.getD (key b) [])) M).getD (key x) []
    from h _ (Or.inl hx)
  clear hx
  induction B with
  | nil => simp
  | cons b B ih =>
    intro M h
    rw [List.foldl_cons]
    apply ih
    rw [Std.HashMap.getD_insert]
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | ht
      · simp
      exact Or.inl ht
    right
    split
    · rename_i he
      rw [eq_of_beq he]
      exact List.mem_cons_of_mem _ h
    exact h

variable {B : List (List ℕ)} {reject : JoinReject}

/-- Combine a covering family of X-board tranches. Overlap is harmless. -/
theorem joinAt_of_shards {shards : List (List (List ℕ))}
    (covers : ∀ x ∈ B, ∃ s ∈ shards, x ∈ s)
    (checked : ∀ s ∈ shards, joinShard n B reject i j k s = true) :
    joinAt n B reject i j k = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨s,hs,hxs⟩ := covers x hx
  exact List.all_eq_true.mp (checked s hs) _ (List.mem_map_of_mem hxs)

/-- Assemble checks proved separately for the normalized height triples. -/
theorem joinCheck_iff :
    joinCheck n B reject = true ↔
      ∀ i j k : ℕ, i ≤ j → j ≤ k → k+k < n → joinAt n B reject i j k = true := by
  unfold joinCheck
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i j k hij hjk hk
    exact List.all_eq_true.mpr (h i (by omega) j ⟨by omega,hij⟩ k ⟨by omega,hjk⟩)
  intro h i _ j hj k hk
  exact List.all_eq_true.mp (h i j k hj.2 hk.2 (by omega))

/-- Any actual triple occurs in the three nested loops, irrespective of how
its boards are ordered or how many other boards share each key. -/
theorem joinShard_sound {Xs : List (List ℕ)}
    (h : joinShard n B reject i j k Xs = true) (hs : Admissible n T)
    (bx : x ∈ Xs) (by' : y ∈ B) (bz : z ∈ B)
    (hx : ∀ u, u ∈ x ↔ u ∈ plane n T .X i)
    (hy : ∀ u, u ∈ y ↔ u ∈ plane n T .Y j)
    (hz : ∀ u, u ∈ z ↔ u ∈ plane n T .Z k) :
    reject i j k x y z = true := by
  obtain ⟨hxy,hxz,hyz⟩ := shared_keys hs hx hy hz
  have ym := index_contains (yKey n i) (List.mem_map_of_mem (f := markBoard n) by')
  have zm := index_contains (zKey n i j) (List.mem_map_of_mem (f := markBoard n) bz)
  have hx' := List.all_eq_true.mp h _ (List.mem_map_of_mem (f := markBoard n) bx)
  unfold checkX at hx'
  dsimp only at hx'
  rw [hxy] at hx'
  have hy' := List.all_eq_true.mp hx' _ ym
  rw [hxz,hyz] at hy'
  exact List.all_eq_true.mp hy' _ zm

/-- The normalized hash join covers every genuine triple of full planes. -/
theorem joinCheck_sound (h : joinCheck n B reject = true) (hs : Admissible n T)
    (cover : ∀ a h, h ∈ full n T a → ∃ b ∈ B, ∀ u, u ∈ b ↔ u ∈ plane n T a h)
    (hi : i ∈ full n T .X) (hj : j ∈ full n T .Y) (hk : k ∈ full n T .Z)
    (hij : i ≤ j) (hjk : j ≤ k) (hkn : k+k < n) :
    ∃ x y z : List ℕ, (∀ u, u ∈ x ↔ u ∈ plane n T .X i) ∧
      (∀ u, u ∈ y ↔ u ∈ plane n T .Y j) ∧
      (∀ u, u ∈ z ↔ u ∈ plane n T .Z k) ∧ reject i j k x y z = true := by
  obtain ⟨x,bx,hx⟩ := cover .X i hi
  obtain ⟨y,by',hy⟩ := cover .Y j hj
  obtain ⟨z,bz,hz⟩ := cover .Z k hk
  have hit := joinCheck_iff.mp h i j k hij hjk hkn
  exact ⟨x,y,z,hx,hy,hz,joinShard_sound hit hs bx by' bz hx hy hz⟩

end ElasticCube

/-! ## EnumTest -/

namespace ElasticEnum
variable {n r i j a b : ℕ}

theorem row_lt (hr : r < n) : row n r < n := by
  unfold row
  split <;> omega

theorem row_onto (hi : i < n) : ∃ r < n, row n r = i := by
  by_cases h : i ≤ (n-1)/2
  · refine ⟨2*((n-1)/2-i), by omega, ?_⟩
    unfold row
    split <;> omega
  · refine ⟨2*(i-(n-1)/2)-1, by omega, ?_⟩
    unfold row
    split <;> omega

theorem code_lt (hi : i < a) (hj : j < n) : i*n + j < a*n := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  omega

theorem decode (hi : i < n) (r : ℕ) :
    (r*n+i) / n = r ∧ (r*n+i) % n = i := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hi,Nat.zero_add]
  · rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]

theorem code_pair (hr : r < n) (hi : i < n) (hj : j < n) :
    let e := r*n*n+(i*n+j)
    e < n*n*n ∧ e / n / n = r ∧
    left n e = row n r * n + i ∧ right n e = row n r * n + j := by
  dsimp only
  have h := decode hi r
  have h' := decode hj (r*n+i)
  rw [Nat.add_mul, Nat.add_assoc] at h'
  have hl := code_lt (code_lt hr hi) hj
  rw [Nat.add_mul, Nat.add_assoc] at hl
  simp only [left, right, slot, h'.1, h'.2, h.1, h.2, hl, and_self]

theorem tab_get {α : Type} {f : ℕ → α} (h : i < n) (d : α) :
    (tab n f).getD i d = f i := by
  simp [tab, Array.getD, h, Array.getInternal]

theorem bits_keep {f : ℕ → Bool} (hi : i < n) (hf : f i = true) :
    (bits f n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits, Nat.testBit_or]
    by_cases h : i = n
    · subst n
      simp [hf]
    · simp [ih (by omega)]

def Allowed (P : Finset ℕ) (n : ℕ) (p : ℕ) :=
  p < n*n*n ∧ left n p ∈ P ∧ right n p ∈ P

structure Plane (n : ℕ) (ban : ℕ → ℕ → ℕ) (P : Finset ℕ) : Prop where
  pos : 0 < n
  bound : ∀ i ∈ P, i < n*n
  two : ∀ r < n, (P.filter fun i => i / n = r).card = 2
  free : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, (ban a b).testBit c = false

variable {P : Finset ℕ} {ban : ℕ → ℕ → ℕ}

theorem Plane.single_good (H : Plane n ban P) (ha : a ∈ P) (hb : b ∈ P)
    (hi : i < n*n) (hs : slot n i ∈ P) :
    (lookup (singles n ban) a b).testBit i = true := by
  unfold lookup singles
  rw [tab_get (H.bound a ha),tab_get (H.bound b hb)]
  apply bits_keep hi
  simp [H.free a ha b hb _ hs]

theorem Plane.pair_good (H : Plane n ban P) (ha : Allowed P n a)
    (hb : Allowed P n b) (hr : a / n / n = r)
    {k : ℕ} (hi : (r+1)*n+k < n*n) (hs : slot n ((r+1)*n+k) ∈ P) :
    (((pairTable n ban).getD a #[]).getD b 0).testBit k = true := by
  unfold pairTable
  rw [tab_get ha.1,tab_get hb.1]
  simp only [pairKeep, Nat.testBit_shiftRight,hr,Nat.testBit_and]
  simp [H.single_good ha.2.1 hb.2.1 hi hs,H.single_good ha.2.1 hb.2.2 hi hs,
    H.single_good ha.2.2 hb.2.1 hi hs,H.single_good ha.2.2 hb.2.2 hi hs]

theorem Plane.narrow_good (H : Plane n ban P) (ha : Allowed P n a)
    (hr : a / n / n = r) {k : ℕ} (hi : (r+1)*n+k < n*n)
    (hs : slot n ((r+1)*n+k) ∈ P) {prev : List ℕ} (hp : ∀ b ∈ prev, Allowed P n b)
    {w : ℕ} (hw : w.testBit k = true) :
    (narrow ((pairTable n ban).getD a #[]) prev w).testBit k = true := by
  induction prev generalizing w with
  | nil => exact hw
  | cons b bs ih =>
    rw [narrow]
    apply ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    rw [Nat.testBit_and, hw, H.pair_good ha (hp b List.mem_cons_self) hr hi hs]
    rfl

def freeRows (n : ℕ) (P : Finset ℕ) (r fuel w : ℕ) : Prop :=
  ∀ t < fuel, ∀ i < n, row n (r+t)*n+i ∈ P → w.testBit (t*n+i) = true

theorem tail_free {fuel w : ℕ} (hf : freeRows n P r (fuel+1) w) :
    freeRows n P (r+1) fuel (w >>> n) := by
  intro t ht i hi hp
  rw [Nat.testBit_shiftRight, show n+(t*n+i)=(t+1)*n+i by rw [Nat.succ_mul]; omega]
  exact hf (t+1) (by omega) i hi (by rwa [show r+(t+1)=r+1+t by omega])

theorem Plane.rows_good (H : Plane n ban P) (ha : Allowed P n a)
    (hr : a / n / n = r) {prev : List ℕ} (hp : ∀ b ∈ prev, Allowed P n b)
    {fuel w : ℕ} (he : r + (fuel+1) = n) (hf : freeRows n P r (fuel+1) w) :
    freeRows n P (r+1) fuel (narrow ((pairTable n ban).getD a #[]) prev (w >>> n)) := by
  intro t ht i hi hm
  apply H.narrow_good ha hr _ _ hp (tail_free hf t ht i hi hm)
  · rw [← Nat.add_assoc, ← Nat.add_mul]
    exact code_lt (by omega) hi
  · rw [← Nat.add_assoc, ← Nat.add_mul]
    simp only [slot, (decode hi (r+1+t)).1, (decode hi (r+1+t)).2]
    exact hm

theorem Plane.row_pair (H : Plane n ban P) (hr : r < n) :
    ∃ i < n, ∃ j < n, i < j ∧ row n r*n + i ∈ P ∧ row n r*n + j ∈ P ∧
    ∀ z ∈ P, z/n = row n r → z = row n r*n + i ∨ z = row n r*n + j := by
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp (H.two _ (row_lt hr))
  have he : ∀ z, (z ∈ P ∧ z/n = row n r) ↔ (z=x ∨ z=y) := by
    intro z
    have hm : z ∈ (P.filter fun i => i / n = row n r) ↔ z = x ∨ z = y := by rw [hset]; simp
    exact Finset.mem_filter.symm.trans hm
  obtain ⟨hx,hx'⟩ := (he x).mpr (Or.inl rfl)
  obtain ⟨hy,hy'⟩ := (he y).mpr (Or.inr rfl)
  have ex : row n r*n+x%n = x := by
    rw [← hx', Nat.mul_comm]
    exact Nat.div_add_mod x n
  have ey : row n r*n+y%n = y := by
    rw [← hy', Nat.mul_comm]
    exact Nat.div_add_mod y n
  by_cases h : x%n < y%n
  · refine ⟨x%n, Nat.mod_lt _ H.pos, y%n, Nat.mod_lt _ H.pos, h, ?_⟩
    rw [ex,ey]
    exact ⟨hx,hy,fun z hz hz' => (he z).mp ⟨hz,hz'⟩⟩
  · refine ⟨y%n, Nat.mod_lt _ H.pos, x%n, Nat.mod_lt _ H.pos, by omega, ?_⟩
    rw [ex,ey]
    exact ⟨hy,hx,fun z hz hz' => ((he z).mp ⟨hz,hz'⟩).symm⟩

theorem Plane.choice_good (H : Plane n ban P) {fuel w : ℕ} (hr : r < n)
    (hf : freeRows n P r (fuel+1) w) :
    ∃ ij ∈ getChoices (choicesTable n) (2^n-1) w,
    let a := r*n*n + ij
    Allowed P n a ∧ a/n/n = r ∧
    ∀ z ∈ P, z/n = row n r → z = left n a ∨ z = right n a := by
  obtain ⟨i,hi,j,hj,hij,hip,hjp,hz⟩ := H.row_pair hr
  have hi' : (w % 2^n).testBit i = true := by
    rw [Nat.testBit_mod_two_pow]
    simpa only [hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add] using
      hf 0 (by omega) i hi hip
  have hj' : (w % 2^n).testBit j = true := by
    rw [Nat.testBit_mod_two_pow]
    simpa only [hj, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add] using
      hf 0 (by omega) j hj hjp
  refine ⟨i*n+j,?_,?_⟩
  · rw [getChoices, choicesTable, Nat.and_two_pow_sub_one_eq_mod,
      tab_get (Nat.mod_lt w (Nat.two_pow_pos n)),choices]
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩
    simp only [hi', ite_true]
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,
      by simp [hij,hj']⟩,rfl⟩
  · obtain ⟨ha,ha',hl,hr'⟩ := code_pair hr hi hj
    dsimp only [Allowed]
    rw [hl, hr']
    exact ⟨⟨ha,hip,hjp⟩,ha',hz⟩

theorem Plane.viable_good (H : Plane n ban P) {fuel w : ℕ} (he : r + fuel = n)
    (hf : freeRows n P r fuel w) :
    viable n (2^n-1) (choicesTable n) fuel w = true := by
  induction fuel generalizing r w with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨ij,hm,_⟩ := H.choice_good (by omega : r < n) hf
    have h : (getChoices (choicesTable n) (2^n-1) w).isEmpty = false := by
      cases h : getChoices (choicesTable n) (2^n-1) w with
      | nil => rw [h] at hm; simp at hm
      | cons => rfl
    rw [viable,h,ih (by omega) (tail_free hf)]
    rfl

/-- Following the row pairs of any eligible plane gives a successful branch. -/
theorem Plane.explore_good (H : Plane n ban P) {fuel w : ℕ} {prev : List ℕ}
    (he : r+fuel = n) (hf : freeRows n P r fuel w)
    (ha : ∀ b ∈ prev, Allowed P n b)
    (hc : ∀ t < r, ∀ z ∈ P, z/n = row n t → z ∈ chosen n prev) :
    ∃ L ∈ explore n (2^n-1) (choicesTable n) (pairTable n ban) fuel r w prev,
      ∀ i, i ∈ L ↔ i ∈ P := by
  induction fuel generalizing r w prev with
  | zero =>
    refine ⟨chosen n prev,by rw [explore]; exact List.mem_cons_self,?_⟩
    intro i
    constructor
    · intro hi
      obtain ⟨b,hb,hi'⟩ := List.mem_flatMap.mp hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi'
      rcases hi' with rfl | rfl
      · exact (ha b hb).2.1
      · exact (ha b hb).2.2
    · intro hi
      obtain ⟨t,ht,het⟩ := row_onto ((Nat.div_lt_iff_lt_mul H.pos).mpr (H.bound i hi))
      exact hc t (by omega) _ hi het.symm
  | succ fuel ih =>
    obtain ⟨ij,hm,hb,hbr,hbz⟩ := H.choice_good (by omega : r < n) hf
    let b := r*n*n + ij
    have ha' : ∀ c ∈ b::prev, Allowed P n c := by
      intro c h
      rcases List.mem_cons.mp h with rfl | hp
      · exact hb
      · exact ha c hp
    have hc' : ∀ t < r+1, ∀ z ∈ P, z/n = row n t → z ∈ chosen n (b::prev) := by
      intro t ht z hz hz'
      rw [chosen,List.flatMap_cons,List.mem_append]
      by_cases h : t = r
      · subst t
        left
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact hbz z hz hz'
      · exact Or.inr (hc t (by omega) z hz hz')
    have hf' := H.rows_good hb hbr ha he hf
    have he' : r+1+fuel = n := by omega
    have hv := H.viable_good he' hf'
    obtain ⟨L,hL,hL'⟩ := ih he' hf' ha' hc'
    refine ⟨L,?_,hL'⟩
    rw [explore]
    refine List.mem_flatMap.mpr ⟨ij,hm,?_⟩
    dsimp only
    rw [ite_eq_left hv]
    exact hL

theorem boards_complete {n : Nat} (hn : 0 < n) (ban : Nat → Nat → Nat) (P : Finset Nat)
    (hp : ∀ i ∈ P, i < n*n) (hr : ∀ r < n, (P.filter fun i => i / n = r).card = 2)
    (hb : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, (ban a b).testBit c = false) :
    ∃ L ∈ boards n ban, ∀ i, i ∈ L ↔ i ∈ P := by
  have h : Plane n ban P := ⟨hn,hp,hr,hb⟩
  unfold boards
  apply h.explore_good (Nat.zero_add _)
  · intro t ht i hi _
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (code_lt ht hi)
  · simp
  · simp

end ElasticEnum

/-! ## EndCheck -/

namespace ElasticCube

open Finset

theorem castRow_eq (n i : ℕ) (js : List ℕ) :
    castRow ((rayTable n).getD i #[]) js = shadow (mkRays n) i js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [castRow,shadow,ih]; rfl

theorem castPairs_eq (n : ℕ) (is js : List ℕ) :
    castPairs (rayTable n) is js = cross (mkRays n) is js := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [castPairs,cross,castRow_eq,ih]

theorem catalog_complete {n : ℕ} (hn : 0 < n) {S : Finset Pt} (h : Admissible n S) :
    Covers n (catalog n) S := by
  intro a i hi
  exact ElasticEnum.boards_complete hn (ray n) (plane n S a i)
    (fun _ hx => plane_lt h hx) (fun _ hj => plane_row_eq_two h hi hj)
    (fun _ hb _ hc _ hd => plane_safe h hb hc hd)

theorem runAll_ok {n : ℕ} {B : List (List ℕ)} {r : JoinReject} (h : runAll n B r = true) :
    joinCheck n B r = true := by
  apply joinCheck_iff.mpr
  intro i j k hij hjk hk
  have hm : (i,j,k) ∈ heights n := by
    unfold heights
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨k,
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hij,hjk⟩⟩,rfl⟩⟩⟩
  apply joinAt_of_shards (shards:=pieces B)
  · intro x hx
    exact ⟨_,List.mem_map.mpr ⟨(hash x).toNat % 12,List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩,
      List.mem_filter.mpr ⟨hx,beq_self_eq_true _⟩⟩
  · intro xs hx
    exact List.all_eq_true.mp h _ (List.mem_flatMap.mpr ⟨(i,j,k),hm,List.mem_map_of_mem hx⟩)

theorem rejectTriple_ok {n : ℕ} (hn : 0 < n) {S : Finset Pt} (h : Admissible n S)
    {B : List (List ℕ)} (hc : Covers n B S)
    {i j k : ℕ} {x y z : List ℕ}
    (hx : ∀ u, u ∈ x ↔ u ∈ plane n S .X i)
    (hy : ∀ u, u ∈ y ↔ u ∈ plane n S .Y j)
    (hz : ∀ u, u ∈ z ↔ u ∈ plane n S .Z k)
    (ok : rejectTriple n (rayTable n) (mayFull n B) (near n (mkRays n)) i j k x y z = true) :
    ∃ a, n ≤ ∑ d ∈ range n, min 2 (2*n - (slice S a d).card) := by
  have X := cast_safe h (fun u hu => (hx u).mp hu)
  have Y := cast_safe h (fun u hu => (hy u).mp hu)
  have Z := cast_safe h (fun u hu => (hz u).mp hu)
  unfold rejectTriple at ok
  dsimp only at ok
  simp only [castPairs_eq] at ok
  split at ok
  · rename_i hit
    obtain ⟨u,hu,hbit⟩ := List.any_eq_true.mp hit
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have hbad := cross_safe h X Y _ (embed_mem h ((hz v).mp hv))
    exact False.elim (Bool.false_ne_true (hbad.symm.trans hbit))
  · have hf : ∀ u ∈ cast n .X i x ++ cast n .Y j y ++ cast n .Z k z, decode n u ∈ S := by
      intro u hu
      simp only [List.mem_append] at hu
      exact hu.elim (fun hv => hv.elim (X u) (Y u)) (Z u)
    have hb : ∀ p ∈ S, (cross (mkRays n) (cast n .X i x) (cast n .Y j y) |||
        cross (mkRays n) (cast n .X i x) (cast n .Z k z) |||
        cross (mkRays n) (cast n .Y j y) (cast n .Z k z) |||
        cross (mkRays n) (cast n .X i x) (cast n .X i x) |||
        cross (mkRays n) (cast n .Y j y) (cast n .Y j y) |||
        cross (mkRays n) (cast n .Z k z) (cast n .Z k z)).testBit (idx n p) = false := by
      intro p hp
      simp only [Nat.testBit_or, cross_safe h X Y p hp, cross_safe h X Z p hp,
        cross_safe h Y Z p hp, cross_safe h X X p hp, cross_safe h Y Y p hp,
        cross_safe h Z Z p hp, Bool.or_false]
    simp only [Bool.or_eq_true] at ok
    rcases ok with (ok | ok) | ok
    · exact ⟨.X, checkAxis_ok hn h hc hf hb ok⟩
    · exact ⟨.Y, checkAxis_ok hn h hc hf hb ok⟩
    · exact ⟨.Z, checkAxis_ok hn h hc hf hb ok⟩

theorem verified_upper {n : ℕ} (hn : 0 < n) (ok : verifyCube n = true) :
    Upper n (n*(2*n-1)) := by
  apply upper_of_normalized_obstruction
  intro S h i hi j hj k hk hij hjk hkn
  have hc := catalog_complete hn h
  obtain ⟨x,y,z,hx,hy,hz,hit⟩ := joinCheck_sound (runAll_ok ok) h hc hi hj hk hij hjk hkn
  exact rejectTriple_ok hn h hc hx hy hz hit

end ElasticCube
