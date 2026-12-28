module
public import Dual
public import DualPack

/-!
# Simultaneous dual budgets

A line weight is one natural number whose fields contain the weights of
that line in different cases. The incidence lists are common to all cases.
The two point masks indicate the forced and optional sites in each case.
-/

@[expose] public section
namespace Bulk.DualPack
open Finset

structure Config where
  k : Nat
  m : Nat
  N : Nat
  M : Nat
  D : Nat
  bound : Nat
  Q : Nat
  degree : Nat

abbrev Config.b (C : Config) := C.k + 1

/-- The demand, maximum charge, and both comparison operands must fit
below the guard bit. These are bounds independent of the candidate masks. -/
def Fits (C : Config) : Prop :=
  C.D < 2^C.k ∧ C.Q < 2^C.k ∧ C.degree * C.Q < 2^C.k ∧
  C.D * C.N + 2 * (C.M * C.Q) + C.N * C.D < 2^C.k ∧
  C.D * (C.bound+1) + C.N * (C.degree * C.Q) < 2^C.k

def Incidence (C : Config) (H : Nat → List Nat) (L : Nat → Finset Nat) : Prop :=
  ∀ p < C.N, (H p).Nodup ∧ (H p).length ≤ C.degree ∧
    (H p).toFinset = (range C.M).filter (fun i => p ∈ L i)

def support (C : Config) (A : Nat → Nat) (j : Nat) :=
  (range C.N).filter fun p => (A p).testBit (C.b*j) = true

def sumAt (xs : List Nat) (w : Nat → Nat) : Nat := (xs.map w).sum

def weightsOK (C : Config) (W : Nat → Nat) : Bool :=
  (List.range C.M).all fun i => bounded C.b C.m C.Q (W i)

def demandAt (C : Config) (W : Nat → Nat) (H : Nat → List Nat) (p : Nat) :=
  subtract C.k C.m (C.D * mono C.b C.m) (sumAt (H p) W)

def costs (C : Config) (W : Nat → Nat) (H : Nat → List Nat) (A U : Nat → Nat) :=
  let pts := List.range C.N
  let forced := sumAt pts (fun p => A p &&& mono C.b C.m)
  let extra := sumAt pts (fun p => select C.b C.m (U p) (demandAt C W H p))
  C.D * forced + 2 * sumAt (List.range C.M) W + extra

def limits (C : Config) (W : Nat → Nat) (H : Nat → List Nat) (A : Nat → Nat) :=
  let credit := sumAt (List.range C.N) (fun p => select C.b C.m (A p) (sumAt (H p) W))
  C.D * (C.bound+1) * mono C.b C.m + credit

def check (C : Config) (W : Nat → Nat) (H : Nat → List Nat) (A U : Nat → Nat) : Bool :=
  weightsOK C W && strict C.k C.m (costs C W H A U) (limits C W H A)

variable {C : Config} {H : Nat → List Nat} {W A U : Nat → Nat} {L : Nat → Finset Nat}

def weights (C : Config) (W : Nat → Nat) (j i : Nat) := field C.b (W i) j
def charge (C : Config) (W : Nat → Nat) (L : Nat → Finset Nat) (p j : Nat) :=
  dualCharge (range C.M) L (weights C W j) p

def price (C : Config) (W : Nat → Nat) (L : Nat → Finset Nat) (A U : Nat → Nat) (j : Nat) :=
  C.D * (support C A j).card + 2 * (∑ i ∈ range C.M, weights C W j i) +
    ∑ p ∈ support C U j, (C.D - charge C W L p j)

def threshold (C : Config) (W : Nat → Nat) (L : Nat → Finset Nat) (A : Nat → Nat) (j : Nat) :=
  C.D * (C.bound+1) + ∑ p ∈ support C A j, charge C W L p j

private theorem sumAt_packed {b m : Nat} {xs : List Nat} {w : Nat → Nat}
    (v : Nat → Nat → Nat) (hd : xs.Nodup) (hv : ∀ i ∈ xs.toFinset, w i = packed b m (v i)) :
    sumAt xs w = packed b m (fun j => ∑ i ∈ xs.toFinset, v i j) := by
  rw [sumAt, ← List.sum_toFinset w hd, ← packed_sum]
  exact sum_congr rfl hv

private theorem sumAt_range {b m N : Nat} {w : Nat → Nat}
    (v : Nat → Nat → Nat) (hv : ∀ i < N, w i = packed b m (v i)) :
    sumAt (List.range N) w = packed b m (fun j => ∑ i ∈ range N, v i j) := by
  have he : (List.range N).toFinset = range N := by ext; simp
  rw [← he]
  exact sumAt_packed v List.nodup_range (fun i hi => hv i (by simpa using hi))

private theorem sumAt_select {v : Nat → Nat → Nat} {w : Nat → Nat}
    (C : Config) (S : Nat → Nat) (hv : ∀ p < C.N, w p = packed C.b C.m (v p))
    (hsmall : ∀ p < C.N, ∀ j < C.m, v p j < 2^C.b) :
    sumAt (List.range C.N) (fun p => select C.b C.m (S p) (w p)) =
      packed C.b C.m (fun j => ∑ p ∈ support C S j, v p j) := by
  unfold support
  simp only [sum_filter]
  apply sumAt_range (fun p j => if (S p).testBit (C.b*j) then v p j else 0)
  intro p hp
  rw [hv p hp, select_packed (Nat.succ_pos _) (hsmall p hp)]

private theorem weight_ok (fits : Fits C) (ok : weightsOK C W = true)
    {i : Nat} (hi : i < C.M) :
    W i = packed C.b C.m (fun j => weights C W j i) ∧
      ∀ j < C.m, weights C W j i ≤ C.Q :=
  bounded_sound (Nat.succ_pos _)
    (lt_of_lt_of_le fits.2.1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))

private theorem charge_repr (fits : Fits C) (inc : Incidence C H L)
    (ok : weightsOK C W = true) {p : Nat} (hp : p < C.N) :
    sumAt (H p) W = packed C.b C.m (charge C W L p) ∧
      ∀ j < C.m, charge C W L p j ≤ C.degree * C.Q := by
  obtain ⟨hd,hl,he⟩ := inc p hp
  have hv : ∀ j, charge C W L p j = ∑ i ∈ (H p).toFinset, weights C W j i := by
    intro j
    rw [he, sum_filter]
    rfl
  constructor
  · rw [sumAt_packed (fun i j => weights C W j i) hd]
    · exact packed_congr (fun j _ => (hv j).symm)
    intro i hi
    rw [he] at hi
    exact (weight_ok fits ok (mem_range.mp (mem_filter.mp hi).1)).1
  intro j hj
  rw [hv]
  calc
    _ ≤ ∑ _i ∈ (H p).toFinset, C.Q := by
      apply sum_le_sum
      intro i hi
      rw [he] at hi
      exact (weight_ok fits ok (mem_range.mp (mem_filter.mp hi).1)).2 j hj
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, List.toFinset_card_of_nodup hd]
      exact Nat.mul_le_mul_right _ hl

theorem costs_eq (fits : Fits C) (inc : Incidence C H L)
    (ok : weightsOK C W = true) (A U : Nat → Nat) :
    costs C W H A U = packed C.b C.m (price C W L A U) := by
  have hforced : sumAt (List.range C.N) (fun p => A p &&& mono C.b C.m) =
      packed C.b C.m (fun j => (support C A j).card) := by
    rw [sumAt_range (fun p j => if (A p).testBit (C.b*j) then 1 else 0)
      (fun p _ => indicators (Nat.succ_pos _) _ (A p))]
    apply packed_congr
    intro j _
    rw [← sum_filter]
    simp [support]
  have hdebt : ∀ p < C.N, demandAt C W H p =
      packed C.b C.m (fun j => C.D - charge C W L p j) := by
    intro p hp
    rw [demandAt, (charge_repr fits inc ok hp).1, broadcast (Nat.succ_pos _)]
    exact subtract_packed (fun _ _ => fits.1)
      (fun j hj => lt_of_le_of_lt ((charge_repr fits inc ok hp).2 j hj) fits.2.2.1)
  have hsmall : ∀ p < C.N, ∀ j < C.m, C.D - charge C W L p j < 2^C.b :=
    fun _ _ _ _ => lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_lt_of_le fits.1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  unfold costs
  dsimp only
  rw [hforced, sumAt_range (fun i j => weights C W j i) (fun i hi => (weight_ok fits ok hi).1),
    sumAt_select C U hdebt hsmall, packed_scale, packed_scale, packed_add, packed_add]
  rfl

theorem limits_eq (fits : Fits C) (inc : Incidence C H L)
    (ok : weightsOK C W = true) (A : Nat → Nat) :
    limits C W H A = packed C.b C.m (threshold C W L A) := by
  have hsmall : ∀ p < C.N, ∀ j < C.m, charge C W L p j < 2^C.b :=
    fun _ hp j hj => lt_of_le_of_lt ((charge_repr fits inc ok hp).2 j hj)
      (lt_of_lt_of_le fits.2.2.1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  unfold limits
  dsimp only
  rw [broadcast (Nat.succ_pos _), sumAt_select C A (fun _ hp => (charge_repr fits inc ok hp).1) hsmall,
    packed_add]
  rfl

private theorem support_card (C : Config) (A : Nat → Nat) (j : Nat) :
    (support C A j).card ≤ C.N :=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

private theorem price_small (fits : Fits C) (ok : weightsOK C W = true)
    (L : Nat → Finset Nat) (A U : Nat → Nat) :
    ∀ j < C.m, price C W L A U j < 2^C.k := by
  intro j hj
  have h1 := Nat.mul_le_mul_left C.D (support_card C A j)
  have h2 : ∑ i ∈ range C.M, weights C W j i ≤ C.M * C.Q := by
    calc
      _ ≤ ∑ _i ∈ range C.M, C.Q :=
        sum_le_sum (fun _ hi => (weight_ok fits ok (mem_range.mp hi)).2 j hj)
      _ = _ := by simp
  have h3 : ∑ p ∈ support C U j, (C.D - charge C W L p j) ≤ C.N * C.D := by
    calc
      _ ≤ ∑ _p ∈ support C U j, C.D := sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (support_card C U j)
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_left 2 h2)) h3)
    fits.2.2.2.1

private theorem threshold_small (fits : Fits C) (inc : Incidence C H L)
    (ok : weightsOK C W = true) (A : Nat → Nat) :
    ∀ j < C.m, threshold C W L A j < 2^C.k := by
  intro j hj
  apply lt_of_le_of_lt _ fits.2.2.2.2
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _p ∈ support C A j, C.degree * C.Q :=
      sum_le_sum (fun _ hp =>
        (charge_repr fits inc ok (mem_range.mp (mem_filter.mp hp).1)).2 j hj)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (support_card C A j)

/-- Every accepted packed word establishes each corresponding scalar budget. -/
theorem check_sound (fits : Fits C) (inc : Incidence C H L)
    (h : check C W H A U = true) : ∀ j < C.m, price C W L A U j < threshold C W L A j := by
  obtain ⟨ok,hc⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [costs_eq fits inc ok, limits_eq fits inc ok] at hc
  exact strict_sound (price_small fits ok L A U) (threshold_small fits inc ok A) hc

/-- Each lane gives an upper bound on all configurations realizing its masks. -/
theorem check_bound (fits : Fits C) (inc : Incidence C H L) (h : check C W H A U = true)
    {j : Nat} (hj : j < C.m) {S : Finset Nat}
    (forced : support C A j ⊆ S) (cover : S \ support C A j ⊆ support C U j)
    (cap : ∀ i < C.M, (S ∩ L i).card ≤ 2) : S.card ≤ C.bound := by
  have lt := check_sound fits inc h j hj
  have le := dual_aggregate C.D (range C.M) L (weights C W j) forced cover
    (fun i hi => cap i (mem_range.mp hi))
  change C.D * S.card + (∑ p ∈ support C A j, charge C W L p j) ≤ price C W L A U j at le
  have step := lt_of_le_of_lt le lt
  unfold threshold at step
  have hlt := Nat.lt_of_add_lt_add_right step
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)

end Bulk.DualPack
