module
public import Mathlib.Data.Finset.Card

/-!
# Distinct packed columns

A list of naturals is a binary matrix. Digit i of each natural is an entry
of column i. Columns are read in list order, with true preceding false.
The check compares all adjacent pairs in parallel. Only its correctness
proof uses the scalar rank of an individual column.
-/

@[expose] public section
namespace Bulk

/-- The binary rank of a column, taking true as digit zero. -/
def rank : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, i => (if p.testBit i then 0 else 2^ps.length) + rank ps i

/-- Bit i indicates that column i strictly precedes column i+1.
Where the current bits differ use p, otherwise retain the tail result. -/
def increasingMask : List Nat → Nat
  | [] => 0
  | p::ps =>
    let prev := increasingMask ps
    prev ^^^ ((prev ^^^ p) &&& (p ^^^ (p >>> 1)))

/-- All w columns occur in strictly increasing order. -/
def unique (L : List Nat) (w : Nat) : Bool :=
  let mask := 2^(w-1)-1
  (increasingMask L &&& mask) == mask

theorem rank_lt (L : List Nat) (i : Nat) : rank L i < 2^L.length := by
  induction L with
  | nil => simp [rank]
  | cons p ps ih =>
    rw [rank, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem increasingMask_test (L : List Nat) (i : Nat) :
    (increasingMask L).testBit i = true ↔ rank L i < rank L (i+1) := by
  induction L with
  | nil => simp [increasingMask, rank]
  | cons p ps ih =>
    have h1 := rank_lt ps i
    have h2 := rank_lt ps (i+1)
    simp only [increasingMask, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.add_comm 1 i, rank]
    cases p.testBit i <;> cases p.testBit (i+1) <;> simp [ih] <;> omega

theorem unique_step {L : List Nat} {w i : Nat} (h : unique L w = true)
    (hi : i+1 < w) : rank L i < rank L (i+1) := by
  apply (increasingMask_test L i).mp
  have hm := congrArg (fun a : Nat => a.testBit i) (eq_of_beq h)
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,show i < w - 1 by omega] using hm

theorem unique_lt {L : List Nat} {w i j : Nat} (h : unique L w = true)
    (hij : i < j) (hj : j < w) : rank L i < rank L j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have he := unique_step h hj
    by_cases hi : i = j
    · subst i
      exact he
    · exact Nat.lt_trans (ih (by omega) (by omega)) he

theorem rank_eq {L : List Nat} {i j : Nat}
    (e : ∀ p ∈ L, Nat.testBit p i = Nat.testBit p j) : rank L i = rank L j := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rw [rank, rank, e p List.mem_cons_self, ih (fun q hq => e q (List.mem_cons_of_mem _ hq))]

theorem unique_ok {L : List Nat} {w : Nat} (h : unique L w = true) {i j : Nat}
    (hi : i < w) (hj : j < w) (e : ∀ p ∈ L, Nat.testBit p i = Nat.testBit p j) :
    i = j := by
  have he := rank_eq e
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((Nat.ne_of_lt (unique_lt h hlt hj)) he)
  · exact heq
  · exact False.elim ((Nat.ne_of_lt (unique_lt h hgt hi)) he.symm)

theorem unique_le {L : List Nat} {w i j : Nat} (h : unique L w = true)
    (hij : i ≤ j) (hj : j < w) : rank L i ≤ rank L j := by
  rcases Nat.eq_or_lt_of_le hij with he | hl
  · rw [he]
  · exact Nat.le_of_lt (unique_lt h hl hj)

/-- A single comparison at the boundary suffices for two sorted shards. -/
theorem unique_cross {L M : List Nat} {w v : Nat} (hL : unique L w = true)
    (hM : unique M v = true) (h : rank L (w-1) < rank M 0) {i j : Nat}
    (hi : i < w) (hj : j < v) : rank L i < rank M j := by
  exact lt_of_le_of_lt (unique_le hL (show i ≤ w - 1 by omega) (by omega))
    (lt_of_lt_of_le h (unique_le hM (Nat.zero_le j) hj))

end Bulk
