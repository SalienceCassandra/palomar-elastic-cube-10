module
public import Capacity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

@[expose] public section
namespace Bulk
open Finset

abbrev Grid := Nat → Bool
abbrev Rules := Nat → List (Nat × Nat)

def Free (R : Rules) (m : Nat) (P : Grid) (t : Nat) : Prop :=
  ∀ z ∈ R t, z.1 < m → z.2 < m → P z.1 = true → P z.2 = true → False

def openAt (R : Rules) (n d : Nat) (P : Grid) (r c : Nat) : Prop :=
  if r < d then P (r*n+c) = true else Free R (d*n) P (r*n+c)

def places (n : Nat) (P : Grid) (r : Nat) :=
  (range n).filter (fun c => P (r*n+c) = true)

def Room (n : Nat) (f : Nat → Nat → Prop) : Prop :=
  (∀ r < n, ∃ a < n, ∃ b < n, a < b ∧ f r a ∧ f r b) ∧
  (∀ c < n, ∃ a < n, ∃ b < n, a < b ∧ f a c ∧ f b c)

structure Good (R : Rules) (n d : Nat) (P : Grid) : Prop where
  exactRow : ∀ r < d, (places n P r).card = 2
  legal : ∀ r < d, ∀ c < n, P (r*n+c) = true → Free R (r*n) P (r*n+c)
  room : Room n (openAt R n d P)

variable {n d i j m : Nat} {R : Rules} {P Q : Grid}

theorem Free.mono (h : Free R m P i) (hle : j ≤ m) : Free R j P i :=
  fun z hz hx hy => h z hz (lt_of_lt_of_le hx hle) (lt_of_lt_of_le hy hle)

theorem Good.prev (h : Good R n (d+1) P) : Good R n d P := by
  have sub : ∀ r c, c < n → openAt R n (d+1) P r c → openAt R n d P r c := by
    intro r c hc
    unfold openAt
    by_cases hrd : r < d
    · rw [ite_eq_left hrd, ite_eq_left (by omega : r < d+1)]
      exact id
    rw [ite_eq_right hrd]
    by_cases he : r = d
    · subst r
      rw [ite_eq_left (by omega : d < d+1)]
      exact h.legal d (by omega) c hc
    rw [ite_eq_right (by omega : ¬ r < d+1)]
    exact fun hv => hv.mono (Nat.mul_le_mul_right n (by omega : d ≤ d+1))
  refine ⟨fun r hr => h.exactRow r (by omega), fun r hr => h.legal r (by omega), ?_, ?_⟩
  · intro r hr
    obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := h.room.1 r hr
    exact ⟨a,ha,b,hb,hab,sub r a ha ua,sub r b hb ub⟩
  · intro c hc
    obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := h.room.2 c hc
    exact ⟨a,ha,b,hb,hab,sub a c hc ua,sub b c hc ub⟩

theorem pair_exists (h : (places n P d).card = 2) :
    ∃ a < n, ∃ b < n, a < b ∧ places n P d = {a,b} := by
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp h
  have ha : a < n := mem_range.mp (mem_filter.mp (show a ∈ places n P d by simp [he])).1
  have hb : b < n := mem_range.mp (mem_filter.mp (show b ∈ places n P d by simp [he])).1
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact ⟨a,ha,b,hb,hh,he⟩
  · exact ⟨b,hb,a,ha,hh,he.trans (pair_comm a b)⟩

def Agree (m : Nat) (P Q : Grid) : Prop := ∀ t < m, P t = Q t

theorem extend_agree (h : Agree (d*n) P Q) (hp : places n P d = places n Q d) :
    Agree ((d+1)*n) P Q := by
  intro t ht
  by_cases hi : t < d*n
  · exact h t hi
  rw [Nat.add_mul, one_mul] at ht
  obtain ⟨c,hc,rfl⟩ : ∃ c < n, t = d*n+c := ⟨t-d*n, by omega, by omega⟩
  have he := Finset.ext_iff.mp hp c
  exact Bool.eq_iff_iff.mpr (by simpa [places,hc] using he)

def pairs (n : Nat) := ((range n) ×ˢ (range n)).filter fun p => p.1 < p.2

/-- A table represents exactly its finitely many columns, indexed by 0..w−1. -/
structure Family where
  w : Nat
  atLane : Nat → Grid

def Covers (R : Rules) (n d : Nat) (A : Family) : Prop :=
  ∀ P, Good R n d P → ∃ i < A.w, Agree (d*n) P (A.atLane i)

def DistinctAt (m : Nat) (A : Family) :=
  ∀ i < A.w, ∀ j < A.w, Agree m (A.atLane i) (A.atLane j) → i = j

def Starts (A : Family) := 0 < A.w

theorem covers_zero {A : Family} (h : Starts A) : Covers R n 0 A :=
  fun _ _ => ⟨0,h,by simp [Agree]⟩

abbrev Gate := Nat → (Nat × Nat) → Bool

def admitted (n : Nat) (A : Family) (g : Gate) : Finset (Nat × (Nat × Nat)) :=
  ((range A.w) ×ˢ pairs n).filter fun v => g v.1 v.2 = true

def ValidGate (R : Rules) (n d : Nat) (A : Family) (g : Gate) : Prop :=
  ∀ P, Good R n (d+1) P → ∀ i < A.w, Agree (d*n) P (A.atLane i) →
    ∀ a < n, ∀ b < n, a < b → places n P d = {a,b} → g i (a,b) = true

variable {A B : Family} {g : Gate}

def Encodes (n d : Nat) (A : Family) (P : Grid) (v : Nat × (Nat × Nat)) :=
  Agree (d*n) P (A.atLane v.1) ∧ places n P d = {v.2.1,v.2.2}

theorem Encodes.agree {v : Nat × (Nat × Nat)}
    (h : Encodes n d A P v) (h' : Encodes n d A Q v) : Agree ((d+1)*n) P Q :=
  extend_agree (fun t ht => (h.1 t ht).trans (h'.1 t ht).symm) (h.2.trans h'.2.symm)

theorem code_exists (cov : Covers R n d A) (gate : ValidGate R n d A g)
    (h : Good R n (d+1) P) : ∃ v ∈ admitted n A g, Encodes n d A P v := by
  obtain ⟨i,hi,ha⟩ := cov P h.prev
  obtain ⟨a,hu,b,hv,hlt,hp⟩ := pair_exists (h.exactRow d (Nat.lt_succ_self _))
  exact ⟨(i,a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr hv⟩,hlt⟩⟩,
      gate P h i hi ha a hu b hv hlt hp⟩,ha,hp⟩

/-- An upper bound on the number of admissible transitions suffices. Each
listed child occupies a different transition. If the budget is exhausted
then any unlisted viable child would have to share a transition. -/
theorem advance (cov : Covers R n d A) (gate : ValidGate R n d A g)
    (right : ∀ i < B.w, Good R n (d+1) (B.atLane i))
    (uniq : DistinctAt ((d+1)*n) B)
    (budget : (admitted n A g).card ≤ B.w) : Covers R n (d+1) B := by
  classical
  let W := range B.w
  have ex : ∀ i ∈ W, ∃ v ∈ admitted n A g, Encodes n d A (B.atLane i) v :=
    fun i hi => code_exists cov gate (right i (mem_range.mp hi))
  choose! f hf he using ex
  have inj : Set.InjOn f (↑W) := by
    intro i hi j hj hij
    have e := he i hi
    rw [hij] at e
    exact uniq i (mem_range.mp hi) j (mem_range.mp hj) (e.agree (he j hj))
  have eq : W.image f = admitted n A g := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hf
    rw [card_image_of_injOn inj, show W = range B.w from rfl, card_range]
    exact budget
  intro P h
  obtain ⟨v,hv,ev⟩ := code_exists cov gate h
  rw [← eq] at hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact ⟨i,mem_range.mp hi,ev.agree (he i hi)⟩

end Bulk
