module
public import Std
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

/-! The independently stated challenge for the 10 by 10 by 10 lattice cube. -/
@[expose] public section
namespace ElasticCube

structure Pt where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

/-- Real affine-line incidence, with r = p + t (q-p). -/
def OnLine (p q r : Pt) : Prop :=
  ∃ t : ℝ, (r.x : ℝ) - p.x = t * ((q.x : ℝ) - p.x) ∧
           (r.y : ℝ) - p.y = t * ((q.y : ℝ) - p.y) ∧
           (r.z : ℝ) - p.z = t * ((q.z : ℝ) - p.z)

def Inside (n : ℕ) (p : Pt) := p.x < n ∧ p.y < n ∧ p.z < n

def General (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ OnLine p q r

def Admissible (n : ℕ) (S : Finset Pt) := (∀ p ∈ S, Inside n p) ∧ General S

def Upper (n b : ℕ) := ∀ S : Finset Pt, Admissible n S → S.card ≤ b

theorem upper10 : Upper 10 190 := by sorry
end ElasticCube
