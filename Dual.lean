module

public import Proof

/-!
# Integer upper certificates for completion of a partial configuration

A line carries a nonnegative integer weight. Its total contribution is at
most twice that weight. Every point receives the sum of the weights of its
incident lines. For an optional point receiving less than D, the certificate
pays the shortfall separately. Truncated natural subtraction implements the
positive part, so neither exact coverage nor a bound on overpayment is needed.
-/

@[expose] public section
namespace Bulk

open Finset ElasticCube

section Counting
variable {α ι : Type*} [DecidableEq α]

/-- Charge received by one point. Repeated lines at different indices are allowed. -/
def dualCharge (I : Finset ι) (L : ι → Finset α) (y : ι → Nat) (p : α) : Nat :=
  ∑ i ∈ I, if p ∈ L i then y i else 0

/-- Pay for the forced points, the remaining line capacities and uncovered demand. -/
def dualCost (D : Nat) (F U : Finset α) (I : Finset ι) (L : ι → Finset α)
    (y : ι → Nat) : Nat :=
  D * F.card + (∑ i ∈ I, (2 - (F ∩ L i).card) * y i) +
    ∑ p ∈ U, (D - dualCharge I L y p)

theorem sum_dualCharge (V : Finset α) (I : Finset ι) (L : ι → Finset α)
    (y : ι → Nat) :
    ∑ p ∈ V, dualCharge I L y p = ∑ i ∈ I, (V ∩ L i).card * y i := by
  unfold dualCharge
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e : V.filter (fun p => p ∈ L i) = V ∩ L i := by ext; simp
  rw [← sum_filter,e,sum_const,smul_eq_mul]

variable {S F U : Finset α}

/-- Aggregate form, useful when a certificate computes point charges directly. -/
theorem dual_aggregate (D : Nat) (I : Finset ι) (L : ι → Finset α) (y : ι → Nat)
    (forced : F ⊆ S) (cover : S \ F ⊆ U) (cap : ∀ i ∈ I, (S ∩ L i).card ≤ 2) :
    D * S.card + (∑ p ∈ F, dualCharge I L y p) ≤
      D * F.card + 2 * (∑ i ∈ I, y i) + ∑ p ∈ U, (D - dualCharge I L y p) := by
  have demand : D * (S \ F).card ≤
      (∑ p ∈ S \ F, dualCharge I L y p) + ∑ p ∈ S \ F, (D - dualCharge I L y p) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p ∈ S \ F, D := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun p _ => by omega)
  have shortfall : (∑ p ∈ S \ F, (D - dualCharge I L y p)) ≤
      ∑ p ∈ U, (D - dualCharge I L y p) :=
    sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => Nat.zero_le _)
  have supply : (∑ p ∈ S, dualCharge I L y p) ≤ 2 * (∑ i ∈ I, y i) := by
    rw [sum_dualCharge, two_mul, ← sum_add_distrib]
    exact sum_le_sum (fun i hi => by
      rw [← two_mul]
      exact Nat.mul_le_mul_right (y i) (cap i hi))
  have charges := sum_sdiff (f := dualCharge I L y) forced
  have size : D * (S \ F).card + D * F.card = D * S.card := by
    rw [← Nat.mul_add, card_sdiff_add_card_eq_card forced]
  omega

/-- Generic finite dual bound. Optional sites may include extra points. -/
theorem dual_count (D : Nat) (I : Finset ι) (L : ι → Finset α) (y : ι → Nat)
    (forced : F ⊆ S) (cover : S \ F ⊆ U) (cap : ∀ i ∈ I, (S ∩ L i).card ≤ 2) :
    D * S.card ≤ dualCost D F U I L y := by
  have h := dual_aggregate D I L y forced cover cap
  have he : (∑ i ∈ I, (2 - (F ∩ L i).card) * y i) +
      (∑ p ∈ F, dualCharge I L y p) = 2 * (∑ i ∈ I, y i) := by
    rw [sum_dualCharge, ← sum_add_distrib, two_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hl : (F ∩ L i).card ≤ 2 :=
      (card_le_card (inter_subset_inter forced (Subset.refl _))).trans (cap i hi)
    rw [← Nat.add_mul, Nat.sub_add_cancel hl, two_mul]
  unfold dualCost
  omega

/-- No separate positivity assumption on D is needed for a strict budget. -/
theorem dual_bound {b : Nat} (D : Nat) (I : Finset ι) (L : ι → Finset α) (y : ι → Nat)
    (forced : F ⊆ S) (cover : S \ F ⊆ U) (cap : ∀ i ∈ I, (S ∩ L i).card ≤ 2)
    (budget : dualCost D F U I L y < D * (b+1)) : S.card ≤ b := by
  apply Nat.le_of_not_lt
  intro h
  exact budget.not_ge ((Nat.mul_le_mul_left D h).trans (dual_count D I L y forced cover cap))

end Counting

section Cube
variable {ι : Type*} {n : Nat} {S F U : Finset Pt}

/-- All triples of distinct points in a line lie on a real affine line. -/
def IsLine (l : Finset Pt) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, ∀ r ∈ l, p ≠ q → p ≠ r → q ≠ r → OnLine p q r

theorem line_cap (hs : Admissible n S) {l : Finset Pt} (hl : IsLine l) :
    (S ∩ l).card ≤ 2 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp h
  obtain ⟨sp,lp⟩ := mem_inter.mp hp
  obtain ⟨sq,lq⟩ := mem_inter.mp hq
  obtain ⟨sr,lr⟩ := mem_inter.mp hr
  exact hs.2 p sp q sq r sr pq pr qr (hl p lp q lq r lr pq pr qr)

theorem cube_dual (D : Nat) (I : Finset ι) (L : ι → Finset Pt) (y : ι → Nat)
    (hs : Admissible n S) (forced : F ⊆ S) (cover : S \ F ⊆ U)
    (lines : ∀ i ∈ I, IsLine (L i)) :
    D * S.card ≤ dualCost D F U I L y :=
  dual_count D I L y forced cover (fun i hi => line_cap hs (lines i hi))

/-- A decidable line check on a concrete list. Repeated entries are harmless. -/
def lineCheck (xs : List Pt) : Bool :=
  xs.all fun p => xs.all fun q => xs.all fun r =>
    decide (p = q ∨ p = r ∨ q = r) || aligned p q r

theorem lineCheck_cap (hs : Admissible n S) {xs : List Pt} (h : lineCheck xs = true) :
    (S ∩ xs.toFinset).card ≤ 2 := by
  apply Nat.le_of_not_lt
  intro hc
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp hc
  simp only [mem_inter, List.mem_toFinset] at hp hq hr
  have h1 := List.all_eq_true.mp h p hp.2
  have h2 := List.all_eq_true.mp h1 q hq.2
  have h3 := List.all_eq_true.mp h2 r hr.2
  exact forbid hs.2 hp.1 hq.1 hr.1 (by simpa [pq,pr,qr] using h3)

theorem cube_dual_checked (D : Nat) (I : Finset ι) (lines : ι → List Pt) (y : ι → Nat)
    (hs : Admissible n S) (forced : F ⊆ S) (cover : S \ F ⊆ U)
    (checks : ∀ i ∈ I, lineCheck (lines i) = true) :
    D * S.card ≤ dualCost D F U I (fun i => (lines i).toFinset) y :=
  dual_count D I _ y forced cover (fun i hi => lineCheck_cap hs (checks i hi))

end Cube
end Bulk
