module
public import Seal
public import ForcedBlock
/-!
Bit routing for a sparse subfamily of the matched triples. Every step
selects one input source for each output bit. Consequently a proof that
the routed marker is set gives one common witness for all the planes.
Neither the masks nor the sequence of shifts need to be trusted.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset
structure Switch where
  mask : Nat
  dist : Nat
  up : Bool

def Switch.pull (s : Switch) (x : Nat) : Nat :=
  let y := if s.up then x <<< s.dist else x >>> s.dist
  x ^^^ ((x ^^^ y) &&& s.mask)

def route : List Switch → Nat → Nat
  | [], x => x
  | s::ss,x => s.pull (route ss x)

theorem switch_witness {s : Switch} {l x : Nat} (h : (s.pull x).testBit l = true) :
    ∃ t, ∀ y : Nat, (s.pull y).testBit l = y.testBit t := by
  have stay : ∀ y : Nat, s.mask.testBit l = false → (s.pull y).testBit l = y.testBit l := by
    intro y e
    simp [Switch.pull,Nat.testBit_xor,Nat.testBit_and,e]
  by_cases hm : s.mask.testBit l = true
  · have step : ∀ y : Nat, (s.pull y).testBit l =
        (if s.up then y <<< s.dist else y >>> s.dist).testBit l := by
      intro y
      simp only [Switch.pull,Nat.testBit_xor,Nat.testBit_and,hm,Bool.and_true]
      cases y.testBit l <;> simp
    rw [step] at h
    by_cases hu : s.up = true
    · rw [ite_eq_left hu, Nat.testBit_shiftLeft] at h
      have he := (Bool.and_eq_true _ _).mp h
      refine ⟨l-s.dist,fun y => ?_⟩
      rw [step,ite_eq_left hu,Nat.testBit_shiftLeft,he.1,Bool.true_and]
    · exact ⟨s.dist+l,fun y => by rw [step,ite_eq_right hu,Nat.testBit_shiftRight]⟩
  · exact ⟨l,fun y => stay y (by simpa using hm)⟩

theorem route_source {P : List Switch} {l b m : Nat} (hb : 0 < b)
    (hl : (route P (DualPack.mono b m)).testBit l = true) :
    ∃ j < m, ∀ y, (route P y).testBit l = y.testBit (b*j) := by
  induction P generalizing l with
  | cons s ss ih =>
    obtain ⟨t,e⟩ := switch_witness (s:=s) (x:=route ss _) hl
    rw [route,e] at hl
    obtain ⟨j,hj,hey⟩ := ih hl
    exact ⟨j,hj,fun y => by rw [route,e,hey]⟩
  | nil =>
    change (DualPack.mono b m).testBit l = true at hl
    rw [DualPack.mono_eq hb] at hl
    induction m with
    | zero => simp [DualPack.packed] at hl
    | succ m ih =>
      rw [show DualPack.packed b (m+1) (fun _ => 1) = DualPack.packed b m (fun _ => 1) + 2^(b*m) by simp [DualPack.packed,Finset.sum_range_succ]] at hl
      have sm : DualPack.packed b m (fun _ => 1) < 2^(b*m) :=
        DualPack.packed_lt (fun _ _ => Nat.one_lt_two_pow hb.ne')
      by_cases h : l < b*m
      · have h' := congrArg (fun v : Nat => v.testBit l)
          (show (DualPack.packed b m (fun _ => 1) + 2^(b*m)) % 2^(b*m) =
             DualPack.packed b m (fun _ => 1) by rw [Nat.add_mod_right,Nat.mod_eq_of_lt sm])
        simp only [Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and] at h'
        obtain ⟨j,hj,e⟩ := ih (h' ▸ hl)
        exact ⟨j,by omega,e⟩
      · have h' : l ≤ b*m := by
          by_contra! hlt
          have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show b*m+1 ≤ l from hlt)
          rw [Nat.pow_succ] at lt
          have eh := Nat.testBit_lt_two_pow (x:=DualPack.packed b m (fun _ => 1) + 2^(b*m))
            (i:=l) (by omega)
          simp [eh] at hl
        exact ⟨m,by omega,fun y => by rw [route,show l = b*m by omega]⟩

def wire (n : Nat) (b : Block) (P : List Switch) (X Y Z : Nat → Nat) (offset len : Nat)
    (live : Nat) : Bool :=
  (List.range len).all fun j =>
    let t := offset+j
    let M := fun a f => ((physical n b a t ^^^ route P (f t)) &&& live) == 0
    M 0 X && M (n*n) Y && M (n*n+n*n) Z

def Routes (n : Nat) (b : Block) (P : List Switch) (X Y Z : Nat → Nat) (live : Nat) :=
  wire n b P X Y Z 0 (n*n) live = true

variable {n l : Nat} {b : Block} {a : Anchor} {P : List Switch} {X Y Z : Nat → Nat}

theorem routed_reads {s m : Nat} (hs : 0 < s)
    (read : Reads n l a (physical n b 0) (physical n b (n*n)) (physical n b (n*n+n*n)))
    (w : Routes n b P X Y Z (route P (DualPack.mono s m)))
    (hl : (route P (DualPack.mono s m)).testBit l = true) : ∃ j < m, Reads n (s*j) a X Y Z := by
  obtain ⟨j,hj,src⟩ := route_source hs hl
  have valid := List.all_eq_true.mp w
  simp only [List.mem_range,Nat.zero_add,Bool.and_eq_true,beq_iff_eq] at valid
  have same : ∀ u v : Nat, ((u ^^^ route P v) &&& route P (DualPack.mono s m)) = 0 →
      v.testBit (s*j) = u.testBit l := by
    intro u v e
    have t := congrArg (fun z => Nat.testBit z l) e
    simp only [Nat.testBit_and,Nat.testBit_xor,hl,Bool.and_true,src,Nat.zero_testBit] at t
    cases h : u.testBit l <;> cases g : v.testBit (s*j) <;> simp_all only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Bool.true_eq_false]
  exact ⟨j,hj,⟨fun t ht => by rw [same _ _ (valid t ht).1.1]; exact read.x t ht,
    fun t ht => by rw [same _ _ (valid t ht).1.2]; exact read.y t ht,
    fun t ht => by rw [same _ _ (valid t ht).2]; exact read.z t ht⟩⟩
end Bulk
