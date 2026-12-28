module
public import Distinct

/-!
# Ordered blocks of packed rows

A block holds one large natural per slot. Each bit position selects one
record, so the records in a block are the columns of the binary matrix
checked by `unique`. A single endpoint comparison per boundary suffices
to carry strict order across a list of blocks.
-/

@[expose] public section
namespace Bulk

structure Block where
  w : Nat
  L : List Nat

abbrev Table := List Block

def width (T : Table) := (T.map Block.w).sum

def rowAt : Table → Nat → Nat → Bool
  | [], _ => fun _ => false
  | b::bs, i =>
    if i < b.w then fun t => (b.L.getD t 0).testBit i
    else rowAt bs (i-b.w)

/-- The last record of one block strictly precedes the next block. -/
def separated (b : Block) : Table → Bool
  | [] => true
  | c::_ => decide (rank b.L (b.w-1) < rank c.L 0)

def ordered (m : Nat) : Table → Bool
  | [] => true
  | b::bs => decide (0 < b.w) && (b.L.length == m) &&
      unique b.L b.w && separated b bs && ordered m bs

theorem width_cons (b : Block) (bs : Table) :
    width (b::bs) = b.w + width bs := by simp [width]

theorem rowAt_head (b : Block) (bs : Table) {i : Nat} (hi : i < b.w) :
    rowAt (b::bs) i = fun t => (b.L.getD t 0).testBit i := by
  simp [rowAt,hi]

theorem rowAt_tail (b : Block) (bs : Table) {i : Nat} (hi : b.w ≤ i) :
    rowAt (b::bs) i = rowAt bs (i-b.w) := by
  simp [rowAt, Nat.not_lt_of_le hi]

theorem allBlocks {T : Table} {P : (Nat → Bool) → Prop}
    (h : ∀ b ∈ T, ∀ i < b.w, P (fun t => (b.L.getD t 0).testBit i)) :
    ∀ i < width T, P (rowAt T i) := by
  induction T with
  | nil => simp [width]
  | cons b bs ih =>
    intro i hi
    rw [width_cons] at hi
    by_cases hu : i < b.w
    · rw [rowAt_head _ _ hu]
      exact h b List.mem_cons_self i hu
    · rw [rowAt_tail _ _ (Nat.le_of_not_lt hu)]
      exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _ (by omega)

theorem ordered_cons {m : Nat} {b : Block} {bs : Table} :
    ordered m (b::bs) = true ↔ 0 < b.w ∧ b.L.length = m ∧
      unique b.L b.w = true ∧ separated b bs = true ∧ ordered m bs = true := by
  simp [ordered, and_assoc]

/-- Scalar comparison for the proof. This does not run during the check. -/
def rowRank : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k+1, f => (if f 0 then 0 else 2^k) + rowRank k (fun t => f (t+1))

theorem rowRank_eq {m : Nat} {x y : Nat → Bool} (h : ∀ t < m, x t = y t) :
    rowRank m x = rowRank m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [rowRank, rowRank, h 0 (by omega)]
    exact congrArg _ (ih (x:=fun t => x (t+1)) (y:=fun t => y (t+1))
      (fun t ht => h (t+1) (by omega)))

theorem rowRank_getD (L : List Nat) (i : Nat) :
    rowRank L.length (fun t => (L.getD t 0).testBit i) = rank L i := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, rowRank, rank]
    exact congrArg ((if p.testBit i then 0 else 2^ps.length) + ·) ih

theorem rowRank_head {m : Nat} {b : Block} (bs : Table)
    (hm : b.L.length = m) {i : Nat} (hi : i < b.w) :
    rowRank m (rowAt (b::bs) i) = rank b.L i := by
  rw [rowAt_head _ _ hi, ← hm, rowRank_getD]

theorem ordered_lt {m : Nat} {T : Table} (h : ordered m T = true) {i j : Nat}
    (hij : i < j) (hj : j < width T) :
    rowRank m (rowAt T i) < rowRank m (rowAt T j) := by
  induction T generalizing i j with
  | nil => simp [width] at hj
  | cons b bs ih =>
    obtain ⟨hw,hm,hu,hs,ht⟩ := ordered_cons.mp h
    rw [width_cons] at hj
    by_cases hi : i < b.w
    · rw [rowRank_head bs hm hi]
      by_cases hj' : j < b.w
      · rw [rowRank_head bs hm hj']
        exact unique_lt hu hij hj'
      rw [rowAt_tail _ _ (Nat.le_of_not_lt hj')]
      have first : rank b.L (b.w-1) < rowRank m (rowAt bs 0) := by
        cases bs with
        | nil => simp [width] at hj; omega
        | cons c cs =>
          obtain ⟨hc,hl,_⟩ := ordered_cons.mp ht
          rw [rowRank_head cs hl hc]
          simpa [separated] using hs
      apply lt_of_le_of_lt (unique_le hu (show i ≤ b.w-1 by omega) (by omega))
      apply lt_of_lt_of_le first
      by_cases hz : j-b.w = 0
      · rw [hz]
      · exact Nat.le_of_lt (ih ht (by omega) (by omega))
    · rw [rowAt_tail _ _ (Nat.le_of_not_lt hi),rowAt_tail _ _ (by omega)]
      exact ih ht (by omega) (by omega)

theorem ordered_ok {m : Nat} {T : Table} (h : ordered m T = true) {i j : Nat}
    (hi : i < width T) (hj : j < width T)
    (e : ∀ t < m, rowAt T i t = rowAt T j t) : i = j := by
  have he := rowRank_eq e
  rcases Nat.lt_trichotomy i j with hl | heq | hg
  · exact False.elim ((Nat.ne_of_lt (ordered_lt h hl hj)) he)
  · exact heq
  · exact False.elim ((Nat.ne_of_lt (ordered_lt h hg hi)) he.symm)

end Bulk
