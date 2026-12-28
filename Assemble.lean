module
public import Route
public import Reject

/-!
A matched block is complete if its contradiction mask and its
checked weighted cases cover every lane. Overlap is harmless.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset

theorem stored_selectors {n i j k live : Nat} {X Y Z : Nat → Nat} {R : Rules}
    {fs us : List Nat}
    (hf : ((List.range (n*n*n)).map (forcedMask n i j k X Y Z) == fs) = true)
    (hu : ((List.range (n*n*n)).map (optionalMask n i j k live R
      (forcedMask n i j k X Y Z)) == us) = true) :
    selectionsOK n i j k live X Y Z R (fun t => fs.getD t 0) (fun t => us.getD t 0) = true := by
  simp only [selectionsOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro t ht
  rw [← eq_of_beq hf, ← eq_of_beq hu]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  exact ⟨rfl,rfl⟩

theorem routed_block {n i j k m s : Nat} {b : Block} {X Y Z F U : Nat → Nat}
    {P : List Switch} {R : Rules} {E : RejectList} (step : 0 < s)
    (valid : validRejects n E = true)
    (all : (((1 <<< b.w)-1) &&& (rejected n E (fixed n i j k b) |||
      route P (DualPack.mono s m))) = (1 <<< b.w)-1)
    (routed : Routes n b P X Y Z (route P (DualPack.mono s m)))
    (cuts : cutsOK n R = true)
    (select : selectionsOK n i j k (DualPack.mono s m) X Y Z R F U = true)
    (weigh : ∀ {t : Nat}, t < m → ∀ {S : Finset Pt}, Admissible n S →
      maskSupport n F (s*t) ⊆ S.image (idx n) →
      S.image (idx n) \ maskSupport n F (s*t) ⊆ maskSupport n U (s*t) →
      (S.image (idx n)).card ≤ n*(2*n-1)) :
    BlockBound n i j k b := by
  intro S a l hs ha hi hj hk hl read
  subst i j k
  have off := rejected_fixed hs ha read valid
  have e := congrArg (fun x : Nat => x.testBit l) all
  simp only [Nat.testBit_and,Nat.testBit_or,off,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,hl,decide_true,Bool.true_and,Bool.false_or] at e
  obtain ⟨t,ht,witness⟩ := routed_reads step read routed e
  simp only [selectionsOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at select
  have inj : Set.InjOn (idx n) (↑S : Set Pt) :=
    fun _ hp _ hq eq => idx_inj (hs.1 _ hp) (hs.1 _ hq) eq
  rw [← card_image_of_injOn inj]
  apply weigh ht hs
  · rw [maskSupport_congr (fun t h => (select t h).1)]
    exact witness.forced_subset hs ha
  · rw [maskSupport_congr (fun t h => (select t h).1),maskSupport_congr (fun t h => (select t h).2)]
    exact witness.optional_subset hs ha (cutsOK_sound cuts) (mono_bit step ht)

theorem realized_bound {n : Nat} {O : Rules} {A : Family} {p : LaneTriple}
    {S : Finset Pt} (catalog : Covers O n n A)
    (h : HeightProof n O A p.i p.j p.k) (hp : p.matchOK n A = true)
    (hs : Admissible n S) (ha : (p.anchor n A).Realized n S) :
    S.card ≤ n*(2*n-1) := by
  obtain ⟨B,good,ord,num,all⟩ := h
  obtain ⟨b,hb,l,hl,read⟩ := packed_match_reads hp catalog good ord num
  exact all b hb hs ha rfl rfl rfl hl read
end Bulk
