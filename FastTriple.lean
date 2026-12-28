module
public import MatchPack

/-! Filter the collinearity rule lists once, before evaluating many matched blocks. -/
@[expose] public section
namespace Bulk

def priorRules (R S : Rules) (n : Nat) : Bool :=
  (List.range n).all fun r => (List.range n).all fun c =>
    S (r*n+c) == (R (r*n+c)).filter (fun z => decide (z.1 < r*n ∧ z.2 < r*n))

def prefixedSafe (S : Rules) (live : Nat) (A : Nat → Nat) (t : Nat) : Nat :=
  let bad := joined (fun z => A z.1 &&& A z.2) (S t)
  live ^^^ (live &&& bad)

def compactRight (R S : Rules) (n : Nat) (b : Block) : Bool :=
  let live := 2^b.w - 1
  let A := fun t => b.L.getD t 0
  (List.range n).all (fun r =>
    let row := fun c => A (r*n+c)
    (exactlyTwo ((List.range n).map row) &&& live) == live &&
    (List.range n).all (fun c =>
      let v := row c &&& live
      (prefixedSafe S live A (r*n+c) &&& v) == v)) &&
  (masksOK n live (selectedOrFree R n n live A) &&& live) == live

def readOK (n i j k : Nat) (b : Block) : Bool :=
  let m := n*n
  let live := 2^b.w-1
  let read := fun off r c => b.L.getD (off + (invRow n r*n+c)) 0 &&& live
  (List.range n).all fun t =>
    (read 0 j t == read m i t) && (read 0 t k == read (m+m) i t) &&
    (read m t k == read (m+m) t j)

def compactTriple (R S : Rules) (n i j k : Nat) (b : Block) : Bool :=
  compactRight R S n b && compactRight R S n (groupBlock b (n*n)) &&
    compactRight R S n (groupBlock b (n*n+n*n)) && readOK n i j k b

variable {R S : Rules} {n i j k : Nat} {b : Block}

theorem compactRight_ok (hp : priorRules R S n = true)
    (hc : compactRight R S n b = true) : rightOK R n n b = true := by
  simp only [priorRules,compactRight,rightOK,Bool.and_eq_true,List.all_eq_true,List.mem_range] at *
  refine ⟨fun r hr => ⟨(hc.1 r hr).1, fun c h => ?_⟩, hc.2⟩
  have t := (hc.1 r hr).2 c h
  unfold prefixedSafe at t
  rw [eq_of_beq (hp r hr c h)] at t
  exact t

theorem compactTriple_ok (hp : priorRules R S n = true)
    (hc : compactTriple R S n i j k b = true) : tripleOK R n i j k b = true := by
  simp only [compactTriple, tripleOK, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨compactRight_ok hp hc.1.1.1, compactRight_ok hp hc.1.1.2⟩,
    compactRight_ok hp hc.1.2⟩, hc.2⟩

end Bulk
