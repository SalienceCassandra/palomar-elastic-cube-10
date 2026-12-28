module
public import WireProof
public import SelectorChunks

@[expose] public section
namespace Bulk
open ElasticCube

def snap (A : Nat → Nat) : Nat × Nat → Nat
  | (p,q) => A p &&& A q

def option2 (n i j k live : Nat) (R : Rules) (A : Nat → Nat) (t : Nat) : Nat :=
  let p := decode n t
  if p.x = i ∨ p.y = j ∨ p.z = k then 0 else
    let bad := joined (snap A) (R t)
    live ^^^ (live &&& bad)

theorem option2_eq {n i j k live : Nat} {R : Rules} {A : Nat → Nat} :
    option2 n i j k live R A = optionalMask n i j k live R A := by
  have e : snap A = fun z => A z.1 &&& A z.2 := by funext z; cases z; rfl
  funext t
  rw [option2,e,optionalMask]

def simpleLine (p q r : Pt) : Bool :=
  if p.x == q.x then
    if p.y == q.y then r.x == p.x && r.y == p.y
    else r.x == p.x && zeroMinor p.z q.z r.z p.y q.y r.y
  else
    zeroMinor p.y q.y r.y p.x q.x r.x && zeroMinor p.z q.z r.z p.x q.x r.x

def pairFast (n t : Nat) : Nat × Nat → Bool
  | (p, q) => p < n*n*n && q < n*n*n && p != q && p != t && q != t &&
      simpleLine (decode n p) (decode n q) (decode n t)

def fast2 (n : Nat) (R : Rules) (s a : Nat) : Bool :=
  (List.range a).all fun t => (R (s+t)).all (pairFast n (s+t))

theorem fast2_ok {n s a : Nat} {R : Rules} (h : fast2 n R s a = true) :
    fastCuts n R s a = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  rintro ⟨p,q⟩ hpq
  have l := List.all_eq_true.mp (List.all_eq_true.mp h j hj) (p,q) hpq
  simp only [pairFast,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at l
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hne⟩,hpt⟩,hqt⟩,lin⟩ := l
  have ne : ∀ x y : Nat, x ≠ y → decode n x ≠ decode n y := by
    intro x y hn e
    have z := congrArg (idx n) e
    rw [idx_decode,idx_decode] at z
    exact hn z
  simp only [Bool.and_eq_true,decide_eq_true_eq,plainLine]
  refine ⟨⟨hp,hq⟩,⟨ne _ _ hne,ne _ _ hpt,ne _ _ hqt⟩,?_⟩
  unfold simpleLine at lin
  by_cases hx : (decode n p).x = (decode n q).x
  · by_cases hy : (decode n p).y = (decode n q).y
    · simpa only [hx,hy,beq_self_eq_true,ne_eq,not_true_eq_false,ite_true,ite_false] using lin
    · simp [hx,hy] at lin ⊢
      exact lin
  · simp [hx] at lin ⊢
    exact lin

end Bulk
