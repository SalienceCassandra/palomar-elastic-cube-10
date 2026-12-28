module
public import Full10
open ElasticCube
public theorem independent_statement10 :
    ∀ S : Finset Pt, (∀ p ∈ S, p.x < 10 ∧ p.y < 10 ∧ p.z < 10) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
        ¬ ∃ t : ℝ, (r.x : ℝ)-p.x = t*((q.x : ℝ)-p.x) ∧
           (r.y : ℝ)-p.y = t*((q.y : ℝ)-p.y) ∧ (r.z : ℝ)-p.z = t*((q.z : ℝ)-p.z)) →
      S.card ≤ 190 :=
  fun S h₁ h₂ => upper10 S ⟨h₁,h₂⟩
#check ElasticCube.upper10
#print axioms ElasticCube.upper10
#check independent_statement10
#print axioms independent_statement10
