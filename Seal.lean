module
public import MatchPack
public import Incidence
public import DualBudget
public import Bridge

/-!
# Composing the two exhaustive checks

A lane in a matched triple table either contains three collinear forced
points or has to fit an integer budget. In a contradictory lane, setting
the optional-point mask to zero is safe. Other lanes keep every possible
additional point. We can check one residue class of lane numbers at a time
by shifting to the low bit of each arithmetic field.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset

def conflicts (n : Nat) (R : Rules) (F : Nat → Nat) : Nat :=
  joined (fun t => F t &&& joined (fun z => F z.1 &&& F z.2) (R t)) (List.range (n*n*n))

def pool (n i j k live : Nat) (R : Rules) (F : Nat → Nat) : Nat → Nat :=
  optionalMask n i j k (live ^^^ (live &&& conflicts n R F)) R F

def fixed (n i j k : Nat) (b : Block) : Nat → Nat :=
  forcedMask n i j k (physical n b 0) (physical n b (n*n)) (physical n b (n*n+n*n))

def stripe (h : Nat) (A : Nat → Nat) (t : Nat) := A t >>> h

variable {n i j k l : Nat} {S : Finset Pt} {R : Rules} {b : Block}

theorem conflict_free {F : Nat → Nat} (hs : Admissible n S)
    (cuts : ValidCuts n R) (hf : maskSupport n F l ⊆ S.image (idx n)) :
    (conflicts n R F).testBit l = false := by
  have mem : ∀ t < n*n*n, (F t).testBit l = true → decode n t ∈ S := by
    intro t ht he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hf (mem_filter.mpr ⟨mem_range.mpr ht,he⟩))
    rwa [decode_idx (hs.1 _ hp)]
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨t,ht,e⟩ := joined_ok.mp h
  rw [Nat.testBit_and,Bool.and_eq_true] at e
  obtain ⟨z,hz,ez⟩ := joined_ok.mp e.2
  rw [Nat.testBit_and,Bool.and_eq_true] at ez
  have ht' := List.mem_range.mp ht
  obtain ⟨ha,hb,eq⟩ := cuts _ ht' z hz
  exact forbid hs.2 (mem _ ha ez.1) (mem _ hb ez.2) (mem t ht' e.1) eq

theorem stripe_eq {C : DualPack.Config} (hn : C.N = n*n*n)
    (A : Nat → Nat) (h r : Nat) :
    DualPack.support C (stripe h A) r = maskSupport n A (h+C.b*r) := by
  simp only [stripe,DualPack.support,maskSupport,hn,Nat.testBit_shiftRight]

theorem lane_bound (hs : Admissible n S) {a : Anchor}
    (ha : a.Realized n S) (hl : l < b.w)
    (read : Reads n l a (physical n b 0) (physical n b (n*n)) (physical n b (n*n+n*n)))
    (cuts : ValidCuts n R)
    {C : DualPack.Config} {H W : Nat → Nat} {I : Nat → List Nat} {ends : Nat → Nat × Nat}
    (hn : C.N = n*n*n) (fit : DualPack.Fits C)
    (lines : scan n C.M C.degree I ends 0 (n*n*n) = true)
    {h r : Nat} (he : l = h+C.b*r) (hr : r < C.m)
    (eq : H = fixed n a.i a.j a.k b)
    (check : DualPack.check C W I (stripe h H)
      (stripe h (pool n a.i a.j a.k ((1 <<< b.w)-1) R H)) = true) :
    S.card ≤ C.bound := by
  subst H
  have inc : DualPack.Incidence C I (lineSet (n*n*n) I) := by
    unfold DualPack.Incidence
    rw [hn]
    exact scan_inc lines
  have f : maskSupport n (fixed n a.i a.j a.k b) l ⊆ S.image (idx n) := read.forced_subset hs ha
  have quiet := conflict_free hs cuts f
  have live : (((1 <<< b.w)-1 : Nat) ^^^
      (((1 <<< b.w)-1) &&& conflicts n R (fixed n a.i a.j a.k b))).testBit l = true := by
    simp [Nat.testBit_xor,Nat.testBit_and,quiet,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hl]
  have pres := read.optional_subset hs ha cuts live
  have inj : Set.InjOn (idx n) (↑S : Set Pt) :=
    fun _ hp _ hq e => idx_inj (hs.1 _ hp) (hs.1 _ hq) e
  rw [← card_image_of_injOn inj]
  apply DualPack.check_bound fit inc check hr
  · rwa [stripe_eq hn,← he]
  · rw [stripe_eq hn,stripe_eq hn,← he]
    exact pres
  · exact fun t _ => scan_capacity lines hs t

/-- One witness per field offset suffices, including a short final stripe. -/
structure Budget (n bound : Nat) (I : Nat → List Nat) (F U : Nat → Nat) (w : Nat)
    (M degree : Nat) (C : DualPack.Config) (W : Nat → Nat → Nat) : Prop where
  size : C.N = n*n*n
  lines : C.M = M
  fan : C.degree = degree
  target : C.bound = bound
  enough : w ≤ C.b*C.m
  fits : DualPack.Fits C
  accepted : ∀ h < C.b, DualPack.check C (W h) I (stripe h F) (stripe h U) = true

def BlockBound (n i j k : Nat) (b : Block) : Prop :=
  ∀ {S : Finset Pt} {a : Anchor} {l : Nat}, Admissible n S → a.Realized n S →
    a.i = i → a.j = j → a.k = k → l < b.w →
    Reads n l a (physical n b 0) (physical n b (n*n)) (physical n b (n*n+n*n)) →
    S.card ≤ n*(2*n-1)

theorem block_bound {M degree : Nat} {I : Nat → List Nat} {ends : Nat → Nat × Nat}
    {C : DualPack.Config} {W : Nat → Nat → Nat}
    (lines : scan n M degree I ends 0 (n*n*n) = true)
    (cuts : ValidCuts n R)
    (cert : Budget n (n*(2*n-1)) I (fixed n i j k b)
      (pool n i j k ((1 <<< b.w)-1) R (fixed n i j k b)) b.w M degree C W) :
    BlockBound n i j k b := by
  intro S a l hs ha hi hj hk hl read
  subst i j k
  rw [← cert.lines,← cert.fan] at lines
  rw [← cert.target]
  have hp : 0 < C.b := Nat.succ_pos _
  have hr : l/C.b < C.m := by
    rw [Nat.div_lt_iff_lt_mul hp,Nat.mul_comm]
    exact lt_of_lt_of_le hl cert.enough
  exact lane_bound hs ha hl read cuts cert.size cert.fits lines
    (Nat.mod_add_div l C.b).symm hr rfl (cert.accepted _ (Nat.mod_lt l hp))

def HeightProof (n : Nat) (O : Rules) (A : Family) (i j k : Nat) : Prop :=
  ∃ T : Table, T.all (tripleOK O n i j k) = true ∧
    ordered (3*(n*n)) T = true ∧ (matchesAt n i j k A).card ≤ width T ∧
    ∀ b ∈ T, BlockBound n i j k b

theorem upper_from_heights {O : Rules} {A : Family} (hn : 0 < n)
    (rules : SoundRules n O) (catalog : Covers O n n A)
    (heights : ∀ i j k, i ≤ j → j ≤ k → k+k < n → HeightProof n O A i j k) :
    Upper n (n*(2*n-1)) := by
  intro S hs
  by_contra! he
  obtain ⟨T,ht,hcard,p,hp,ha⟩ := excess_packed hs he (fun _ h => full_coverage hn rules catalog h)
  obtain ⟨⟨hi,hj,hk⟩,_⟩ := (matchOK_mem p).mp hp
  obtain ⟨B,good,ord,num,all⟩ := heights p.i p.j p.k hi hj hk
  obtain ⟨b,hb,l,hl,read⟩ := packed_match_reads hp catalog good ord num
  exact he.not_ge (hcard ▸ all b hb ht ha rfl rfl rfl hl read)

#print axioms upper_from_heights
#print axioms block_bound
end Bulk
