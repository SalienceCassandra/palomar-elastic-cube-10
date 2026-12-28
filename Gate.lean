module
public import MaskOps
public import Chunks

@[expose] public section
namespace Bulk
open Finset

/-- Remove sites hit by combining the new cell j with any older cell.
The older index is the second coordinate in the supplied rules. -/
def hit (R : Rules) (m : Nat) (A : Nat → Nat) (j t : Nat) : Nat :=
  joined (fun z => A z.2)
    ((R t).filter fun z => decide (z.1 = j ∧ z.2 < m))

def slotMask (R : Rules) (n d live : Nat) (A : Nat → Nat) (u v r c : Nat) : Nat :=
  if r < d then A (r*n+c)
  else if r = d then
    if c = u ∨ c = v then live else 0
  else
    let t := r*n+c
    let M := safe R (d*n) live A t
    let bad := hit R (d*n) A (d*n+u) t ||| hit R (d*n) A (d*n+v) t
    M ^^^ (M &&& bad)

def pairOK (R : Rules) (n d : Nat) (b : Block) (u v : Nat) : Nat :=
  let A := fun t => b.L.getD t 0
  let live := (1 <<< b.w) - 1
  safe R (d*n) live A (d*n+u) &&& safe R (d*n) live A (d*n+v) &&&
    masksOK n live (slotMask R n d live A u v)

variable {R : Rules} {n d i j u v live : Nat} {A : Nat → Nat} {P : Grid}

theorem room_mono {f g : Nat → Nat → Prop} (h : Room n f)
    (sub : ∀ r < n, ∀ c < n, f r c → g r c) : Room n g := by
  constructor
  · intro r hr
    obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := h.1 r hr
    exact ⟨a,ha,b,hb,hab,sub r hr a ha ua,sub r hr b hb ub⟩
  · intro c hc
    obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := h.2 c hc
    exact ⟨a,ha,b,hb,hab,sub a ha c hc ua,sub b hb c hc ub⟩

theorem Free.agree {t m : Nat} {Q : Grid} (h : Free R m P t)
    (e : Agree m P Q) : Free R m Q t := by
  intro z hz hx hy hu hv
  exact h z hz hx hy ((e _ hx).trans hu) ((e _ hy).trans hv)

theorem no_hit {t : Nat} (h : Free R ((d+1)*n) P t)
    (e : Agree (d*n) P (fun u => (A u).testBit i))
    (hj : j < n) (p : P (d*n+j) = true) :
    (hit R (d*n) A (d*n+j) t).testBit i = false := by
  rw [← Bool.not_eq_true]
  intro hc
  obtain ⟨z, hz, he⟩ := joined_ok.mp hc
  simp only [List.mem_filter,decide_eq_true_eq] at hz
  apply h z hz.1
  · rw [hz.2.1, Nat.add_mul, one_mul]
    omega
  · rw [Nat.add_mul, one_mul]
    omega
  · rwa [hz.2.1]
  · exact (e _ hz.2.2).trans he

theorem pairOK_sound {b : Block} (g : Good R n (d+1) P) (hi : i < b.w)
    (e : Agree (d*n) P (fun t => (b.L.getD t 0).testBit i))
    (hu : u < n) (hv : v < n) (eq : places n P d = {u,v}) :
    (pairOK R n d b u v).testBit i = true := by
  let L := (1 <<< b.w) - 1
  have hl : L.testBit i = true := by
    simp [L, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,hi]
  have pu : P (d*n+u) = true :=
    (mem_filter.mp (show u ∈ places n P d by simp [eq])).2
  have pv : P (d*n+v) = true :=
    (mem_filter.mp (show v ∈ places n P d by simp [eq])).2
  unfold pairOK
  dsimp only
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    safe_ok hl, safe_ok hl, masksOK_ok hl]
  refine ⟨⟨(g.legal d (by omega) u hu pu).agree e,
    (g.legal d (by omega) v hv pv).agree e⟩,room_mono g.room ?_⟩
  intro r _ c hc h
  unfold openAt at h
  unfold slotMask
  by_cases hrd : r < d
  · rw [ite_eq_left hrd]
    rw [ite_eq_left (by omega : r < d+1)] at h
    have tm := Nat.mul_le_mul_right n (show r+1 ≤ d by omega)
    rw [Nat.add_mul,one_mul] at tm
    exact (e _ (by omega)).symm.trans h
  rw [ite_eq_right hrd]
  by_cases he : r = d
  · subst r
    rw [ite_eq_left rfl]
    rw [ite_eq_left (by omega : d < d+1)] at h
    have hh : c ∈ places n P d := mem_filter.mpr ⟨mem_range.mpr hc,h⟩
    rw [eq,mem_insert,mem_singleton] at hh
    rw [ite_eq_left hh]
    exact hl
  rw [ite_eq_right he]
  rw [ite_eq_right (by omega : ¬r < d+1)] at h
  have hs := (safe_ok hl).mpr ((h.mono (Nat.mul_le_mul_right n (Nat.le_succ d))).agree e)
  have h1 := no_hit h e hu pu
  have h2 := no_hit h e hv pv
  unfold L at hs
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,hs,h1,h2]
  rfl

theorem pairOK_gate {b : Block} :
    ValidGate R n d ⟨b.w, fun i t => (b.L.getD t 0).testBit i⟩
      (fun i p => (pairOK R n d b p.1 p.2).testBit i) :=
  fun _ g _ hi e _ hu _ hv _ eq => pairOK_sound g hi e hu hv eq

end Bulk
