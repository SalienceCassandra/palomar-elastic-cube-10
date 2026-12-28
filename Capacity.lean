module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Simultaneous occupancy thresholds

Each bit position is a separate case.  A bit reaches threshold t when
it reached threshold t−1 before the new mask and occurs in the new mask.
Only the first two or three thresholds are needed.  Repeated masks
correspond to separate list positions and are counted separately.
-/
namespace Bulk

def stepTwo (s : Nat × Nat) (x : Nat) : Nat × Nat :=
  (s.1 ||| x, s.2 ||| (s.1 &&& x))

/-- At least two input masks contain the bit. -/
def two (L : List Nat) : Nat :=
  (L.foldl stepTwo (0, 0)).2

def stepThree (s : Nat × Nat × Nat) (x : Nat) : Nat × Nat × Nat :=
  (s.1 ||| x, s.2.1 ||| (s.1 &&& x), s.2.2 ||| (s.2.1 &&& x))

/-- Remove the third threshold from the second. -/
def exactlyTwo (L : List Nat) : Nat :=
  let s := L.foldl stepThree (0, 0, 0)
  s.2.1 ^^^ s.2.2

private def hits (n i : Nat) (f : Nat → Nat) : Nat :=
  ((Finset.range n).filter (fun j => (f j).testBit i = true)).card

private theorem hits_succ (n i : Nat) (f : Nat → Nat) :
    hits (n+1) i f = hits n i f + if (f n).testBit i then 1 else 0 := by
  unfold hits
  rw [Finset.range_add_one]
  cases h : (f n).testBit i with
  | false =>
    have he : (insert n (Finset.range n)).filter (fun j => (f j).testBit i = true) =
        (Finset.range n).filter (fun j => (f j).testBit i = true) := by
      ext j
      by_cases hj : j = n
      · simp [hj, h]
      · simp [hj]
    simp [he]
  | true =>
    have he : (insert n (Finset.range n)).filter (fun j => (f j).testBit i = true) =
        insert n ((Finset.range n).filter (fun j => (f j).testBit i = true)) := by
      ext j
      by_cases hj : j = n
      · simp [hj, h]
      · simp [hj]
    rw [he, Finset.card_insert_of_notMem (by simp)]
    rfl

private theorem foldTwo_ok (n i : Nat) (f : Nat → Nat) :
    let s := ((List.range n).map f).foldl stepTwo (0, 0)
    (s.1.testBit i = true ↔ 1 ≤ hits n i f) ∧
    (s.2.testBit i = true ↔ 2 ≤ hits n i f) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append]
    cases h : (f n).testBit i <;>
      simp [stepTwo, Nat.testBit_and, Nat.testBit_or, h, ih, hits_succ]
    omega

private theorem foldThree_ok (n i : Nat) (f : Nat → Nat) :
    let s := ((List.range n).map f).foldl stepThree (0, 0, 0)
    (s.1.testBit i = true ↔ 1 ≤ hits n i f) ∧
    (s.2.1.testBit i = true ↔ 2 ≤ hits n i f) ∧
    (s.2.2.testBit i = true ↔ 3 ≤ hits n i f) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append]
    cases h : (f n).testBit i <;>
      simp [stepThree, Nat.testBit_and, Nat.testBit_or, h, ih, hits_succ]
    omega

theorem two_ok {n i : Nat} {f : Nat → Nat} :
    (two ((List.range n).map f)).testBit i = true ↔
      2 ≤ ((Finset.range n).filter (fun j => (f j).testBit i = true)).card :=
  (foldTwo_ok n i f).2

theorem exactlyTwo_ok {n i : Nat} {f : Nat → Nat} :
    (exactlyTwo ((List.range n).map f)).testBit i = true ↔
      ((Finset.range n).filter (fun j => (f j).testBit i = true)).card = 2 := by
  have h := foldThree_ok n i f
  dsimp only at h
  unfold exactlyTwo
  dsimp only
  rw [Nat.testBit_xor]
  change _ ↔ hits n i f = 2
  let s := ((List.range n).map f).foldl stepThree (0, 0, 0)
  cases h2 : s.2.1.testBit i <;> cases h3 : s.2.2.testBit i <;>
    simp [s] at h2 h3 <;> simp [h2,h3] at h ⊢ <;> omega

end Bulk
