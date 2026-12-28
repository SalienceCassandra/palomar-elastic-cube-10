module
public import Stage

@[expose] public section
namespace Bulk
open Finset

def joined (f : α → Nat) : List α → Nat
  | [] => 0
  | z::zs => f z ||| joined f zs

theorem joined_ok {i : Nat} {f : α → Nat} {L : List α} :
    (joined f L).testBit i = true ↔ ∃ z ∈ L, (f z).testBit i = true := by
  induction L with
  | nil => simp [joined]
  | cons z zs ih => simp [joined, Nat.testBit_or, ih]

def shared (live : Nat) (f : α → Nat) : List α → Nat
  | [] => live
  | z::zs => f z &&& shared live f zs

theorem shared_ok {i live : Nat} {f : α → Nat} {L : List α} (hl : live.testBit i = true) :
    (shared live f L).testBit i = true ↔ ∀ z ∈ L, (f z).testBit i = true := by
  induction L with
  | nil => simp [shared,hl]
  | cons z zs ih => simp [shared, Nat.testBit_and, ih]

def safe (R : Rules) (m live : Nat) (A : Nat → Nat) (t : Nat) : Nat :=
  let bad := joined (fun z => A z.1 &&& A z.2)
                    ((R t).filter (fun z => decide (z.1 < m ∧ z.2 < m)))
  live ^^^ (live &&& bad)

theorem safe_ok {R : Rules} {m live i t : Nat} {A : Nat → Nat} (hl : live.testBit i = true) :
    (safe R m live A t).testBit i = true ↔ Free R m (fun u => (A u).testBit i) t := by
  unfold safe
  simp only [Nat.testBit_xor,Nat.testBit_and,hl,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,joined_ok]
  simp only [List.mem_filter,decide_eq_true_eq,Nat.testBit_and,Bool.and_eq_true,Free]
  grind

theorem pair_iff {n : Nat} {P : Nat → Prop} [DecidablePred P] :
    2 ≤ ((range n).filter P).card ↔ ∃ a < n, ∃ b < n, a < b ∧ P a ∧ P b := by
  rw [show (2:Nat) = 1 + 1 from rfl, ← Nat.lt_iff_add_one_le, Finset.one_lt_card]
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    simp only [mem_filter,mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨a,ha.1,b,hb.1,hh,ha.2,hb.2⟩
    · exact ⟨b,hb.1,a,ha.1,hh,hb.2,ha.2⟩
  · rintro ⟨a,ha,b,hb,hab,ua,ub⟩
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,ua⟩,
      b,mem_filter.mpr ⟨mem_range.mpr hb,ub⟩,ne_of_lt hab⟩

def masksOK (n live : Nat) (f : Nat → Nat → Nat) : Nat :=
  shared live (fun r => two ((List.range n).map (f r))) (List.range n) &&&
  shared live (fun c => two ((List.range n).map (fun r => f r c))) (List.range n)

theorem masksOK_ok {n live i : Nat} {f : Nat → Nat → Nat} (hl : live.testBit i = true) :
    (masksOK n live f).testBit i = true ↔ Room n (fun r c => (f r c).testBit i = true) := by
  simp only [masksOK, Nat.testBit_and,Bool.and_eq_true,shared_ok hl,List.mem_range,two_ok,
    pair_iff, Room]

end Bulk
