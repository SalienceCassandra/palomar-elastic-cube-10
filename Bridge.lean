module
public import UpperCounts
public import Gate
public import Validate
public import Geometry

@[expose] public section
namespace Bulk

theorem pair_gate {R : Rules} {n d : Nat} (b : Block) :
    ValidGate R n d (fam [b]) (fun i p => (pairOK R n d b p.1 p.2).testBit i) := by
  intro P g i hi e u hu v hv _ he
  change i < width [b] at hi
  simp [width] at hi
  change Agree (d*n) P (rowAt [b] i) at e
  rw [rowAt_head _ _ hi] at e
  exact pairOK_sound g hi e hu hv he

def within (level : Nat) (a : Table) : Bool :=
  a.all fun b => decide (b.w ≤ 2^level)

theorem row_step {n d level : Nat} {A B : Table} {R : Rules}
    (cov : Covers R n d (fam A))
    (right : B.all (rightOK R n (d+1)) = true)
    (ord : ordered ((d+1)*n) B = true)
    (sz : within level A = true)
    (budget : total n level A (pairOK R n d) ≤ width B) :
    Covers R n (d+1) (fam B) :=
  advance_packed cov (fun b _ => pair_gate b)
    (fun _ hb => right_ok (List.all_eq_true.mp right _ hb)) ord
    (fun _ hb => of_decide_eq_true (List.all_eq_true.mp sz _ hb)) budget

def origin : Table := [⟨1,[]⟩]

theorem start {R : Rules} {n : Nat} : Covers R n 0 (fam origin) :=
  covers_zero (Nat.zero_lt_succ 0)

theorem next_append {n level : Nat} {f : GateMaker} {T : Table} {b : Block} {k j : Nat}
    (hb : blockTotal n level b f = k) (ht : total n level T f = j) :
    total n level (b::T) f = k+j := by rw [total_cons,hb,ht]

theorem validated_append {n d : Nat} {R : Rules} {T : Table} {b : Block}
    (hb : rightOK R n d b = true) (ht : T.all (rightOK R n d) = true) :
    (b::T).all (rightOK R n d) = true := by simp [hb,ht]

end Bulk
