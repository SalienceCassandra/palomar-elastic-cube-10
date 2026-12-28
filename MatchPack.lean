module
public import MatchCount
public import Chunks
public import Validate
public import Forced

/-!
# A packed table of matched triples at one height triple

Store the three virtual grids consecutively in X,Y,Z order in each
block. Planar coverage gives every valid column three catalog indices.
Strict ordering makes this assignment injective. If the table is at
least as large as the matching index set, it accounts for every match.
-/
@[expose] public section
namespace Bulk
open Finset

def view (s : Nat) (P : Grid) : Grid := fun t => P (s+t)

def groupBlock (b : Block) (s : Nat) : Block := ⟨b.w,b.L.drop s⟩

def tripleOK (R : Rules) (n i j k : Nat) (b : Block) : Bool :=
  let m := n*n
  let live := 2^b.w-1
  let read := fun off r c => b.L.getD (off + (invRow n r*n+c)) 0 &&& live
  rightOK R n n b && rightOK R n n (groupBlock b m) &&
    rightOK R n n (groupBlock b (m+m)) &&
    (List.range n).all fun t =>
      (read 0 j t == read m i t) &&
      (read 0 t k == read (m+m) i t) &&
      (read m t k == read (m+m) t j)

def TripleGood (R : Rules) (n i j k : Nat) (P : Grid) : Prop :=
  Good R n n (view 0 P) ∧ Good R n n (view (n*n) P) ∧
    Good R n n (view (n*n+n*n) P) ∧
    links n i j k (view 0 P) (view (n*n) P) (view (n*n+n*n) P) = true

def Coded (m : Nat) (A : Family) (P : Grid) (u : TripleId) : Prop :=
  Agree m (view 0 P) (A.atLane u.1) ∧
  Agree m (view m P) (A.atLane u.2.1) ∧
  Agree m (view (m+m) P) (A.atLane u.2.2)

variable {n i j k m : Nat} {b : Block} {A : Family} {R : Rules}
  {P Q : Grid} {u : TripleId} {T : Table}

theorem tripleOK_sound (h : tripleOK R n i j k b = true) :
    ∀ l < b.w, TripleGood R n i j k (fun t => (b.L.getD t 0).testBit l) := by
  intro l hl
  simp only [tripleOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,h⟩ := h
  refine ⟨?_,?_,?_,links_iff.mpr ?_⟩
  · unfold view; simpa using right_ok hx l hl
  · unfold view; simpa [groupBlock,List.getD_eq_getElem?_getD] using right_ok hy l hl
  · unfold view; simpa [groupBlock,List.getD_eq_getElem?_getD] using right_ok hz l hl
  · intro t ht
    have same {x y : Nat} (he : x &&& (2^b.w-1) = y &&& (2^b.w-1)) :
        x.testBit l = y.testBit l := by
      have he' := congrArg (fun v : Nat => v.testBit l) he
      simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hl] using he'
    obtain ⟨⟨h1,h2⟩,h3⟩ := h t ht
    exact ⟨same h1,same h2,same h3⟩

theorem Coded.agree (h : Coded m A P u) (h' : Coded m A Q u) :
    Agree (3*m) P Q := by
  intro t ht
  by_cases h0 : t < m
  · simpa only [view,Nat.zero_add] using (h.1 t h0).trans (h'.1 t h0).symm
  by_cases h1 : t < m+m
  · have he := (h.2.1 (t-m) (by omega)).trans (h'.2.1 (t-m) (by omega)).symm
    simpa only [view, Nat.add_sub_of_le (Nat.le_of_not_lt h0)] using he
  · have he := (h.2.2 (t-(m+m)) (by omega)).trans (h'.2.2 (t-(m+m)) (by omega)).symm
    simpa only [view, Nat.add_sub_of_le (Nat.le_of_not_lt h1)] using he

theorem triple_code (hi : i < n) (hj : j < n) (hk : k < n) (cov : Covers R n n A)
    (h : TripleGood R n i j k P) :
    ∃ u ∈ matchesAt n i j k A, Coded (n*n) A P u := by
  obtain ⟨x,hx,hX⟩ := cov _ h.1
  obtain ⟨y,hy,hY⟩ := cov _ h.2.1
  obtain ⟨z,hz,hZ⟩ := cov _ h.2.2.1
  refine ⟨(x,y,z),matchesAt_mem.mpr ⟨⟨hx,hy,hz⟩,links_iff.mpr ?_⟩,hX,hY,hZ⟩
  intro t ht
  have elt {r c : Nat} (hr : r < n) (hc : c < n) : invRow n r*n+c < n*n :=
    ElasticEnum.code_lt (invRow_ok hr).1 hc
  dsimp only
  rw [← hX _ (elt hj ht), ← hY _ (elt hi ht), ← hX _ (elt ht hk),
      ← hZ _ (elt hi ht), ← hY _ (elt ht hk), ← hZ _ (elt ht hj)]
  exact links_iff.mp h.2.2.2 t ht

theorem matches_covered (hi : i < n) (hj : j < n) (hk : k < n)
    (cov : Covers R n n A) (good : T.all (tripleOK R n i j k) = true)
    (ord : ordered (3*(n*n)) T = true)
    (budget : (matchesAt n i j k A).card ≤ width T) :
    ∀ u ∈ matchesAt n i j k A, ∃ l < width T, Coded (n*n) A (rowAt T l) u := by
  classical
  have hg := allBlocks (P:=TripleGood R n i j k)
    (fun b hb => tripleOK_sound (List.all_eq_true.mp good b hb))
  let W := range (width T)
  have ex : ∀ l ∈ W, ∃ u ∈ matchesAt n i j k A, Coded (n*n) A (rowAt T l) u :=
    fun l hl => triple_code hi hj hk cov (hg l (mem_range.mp hl))
  choose! f hf he using ex
  have hinj : Set.InjOn f (↑W) := by
    intro l hl l' hl' hll
    have hlc := he l hl
    rw [hll] at hlc
    exact ordered_ok ord (mem_range.mp hl) (mem_range.mp hl') (hlc.agree (he l' hl'))
  have all : W.image f = matchesAt n i j k A := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    rw [card_image_of_injOn hinj,show W = range (width T) from rfl,card_range]
    exact budget
  intro u hu
  rw [← all] at hu
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
  exact ⟨l,mem_range.mp hl,he l hl⟩

theorem rowAt_mem {l : Nat} (hl : l < width T) :
    ∃ b ∈ T, ∃ q < b.w, rowAt T l = fun t => (b.L.getD t 0).testBit q := by
  induction T generalizing l with
  | nil => simp [width] at hl
  | cons b bs ih =>
    rw [width_cons] at hl
    by_cases h : l < b.w
    · exact ⟨b,List.mem_cons_self,l,h,rowAt_head b bs h⟩
    obtain ⟨c,hc,q,hq,he⟩ := ih (l:=l-b.w) (by omega)
    exact ⟨c,List.mem_cons_of_mem _ hc,q,hq,
      (rowAt_tail b bs (Nat.le_of_not_lt h)).trans he⟩

/-- Read a mask by physical slot number, as consumed by forcedMask. -/
def physical (n : Nat) (b : Block) (off t : Nat) : Nat :=
  b.L.getD (off + (invRow n (t/n)*n+t%n)) 0

theorem physical_ok {lane off v : Nat}
    (he : Agree (n*n) (view off (fun t => (b.L.getD t 0).testBit lane)) (A.atLane v)) :
    ∀ t < n*n, (physical n b off t).testBit lane = true ↔ t ∈ laneBoard n A v := by
  intro t ht
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at ht)
  have hr := (Nat.div_lt_iff_lt_mul hn).mpr ht
  have hc := Nat.mod_lt t hn
  have h := he _ (ElasticEnum.code_lt (invRow_ok hr).1 hc)
  have h' := laneBit_ok A v hr hc
  rw [Nat.mul_comm (t/n),Nat.div_add_mod] at h'
  exact (show (physical n b off t).testBit lane = true ↔ laneBit n A v (t/n) (t%n) = true
    from eq_iff_eq_cancel_right.mpr h).trans h'

theorem packed_match_reads {p : LaneTriple} (hm : p.matchOK n A = true)
    (cov : Covers R n n A) (good : T.all (tripleOK R n p.i p.j p.k) = true)
    (ord : ordered (3*(n*n)) T = true)
    (budget : (matchesAt n p.i p.j p.k A).card ≤ width T) :
    ∃ b ∈ T, ∃ l < b.w,
      Reads n l (p.anchor n A) (physical n b 0) (physical n b (n*n))
        (physical n b (n*n+n*n)) := by
  obtain ⟨⟨hij,hjk,hkn⟩,h⟩ := (matchOK_mem p).mp hm
  obtain ⟨q,hq,he⟩ := matches_covered (by omega) (by omega) (by omega) cov good ord budget _ h
  obtain ⟨b,hb,l,hl,heq⟩ := rowAt_mem hq
  rw [heq] at he
  exact ⟨b,hb,l,hl,physical_ok he.1,physical_ok he.2.1,physical_ok he.2.2⟩

end Bulk
