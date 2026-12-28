module
public import Geometry

public import Dual
/-!
# Three coordinate planes and the remaining points

A hypothetical excess supplies one full plane perpendicular to each axis.
After the cube symmetries the three heights are ordered. The three planar
lists must agree on their pairwise intersections. Their union is forced,
and any further point lies off all lines through pairs of forced points.
These are the two set inclusions used by the dual counting inequality.
-/

@[expose] public section
namespace Bulk
open Finset ElasticCube

/-- Height and local row-major board for each of the X, Y and Z planes. -/
structure Anchor where
  i : Nat
  j : Nat
  k : Nat
  x : List Nat
  y : List Nat
  z : List Nat

def Anchor.Catalogued (a : Anchor) (B : List (List Nat)) : Prop :=
  a.x ∈ B ∧ a.y ∈ B ∧ a.z ∈ B

/-- The comparisons respectively test the XY, XZ and YZ intersections. -/
def Anchor.Matched (a : Anchor) (n : Nat) : Prop :=
  a.i ≤ a.j ∧ a.j ≤ a.k ∧ a.k+a.k < n ∧
  ∀ t < n, (a.j*n+t ∈ a.x ↔ a.i*n+t ∈ a.y) ∧
    (t*n+a.k ∈ a.x ↔ a.i*n+t ∈ a.z) ∧
    (t*n+a.k ∈ a.y ↔ t*n+a.j ∈ a.z)

structure Anchor.Realized (a : Anchor) (n : Nat) (S : Finset Pt) : Prop where
  hx : ∀ u, u ∈ a.x ↔ u ∈ plane n S .X a.i
  hy : ∀ u, u ∈ a.y ↔ u ∈ plane n S .Y a.j
  hz : ∀ u, u ∈ a.z ↔ u ∈ plane n S .Z a.k

def Anchor.codes (a : Anchor) (n : Nat) : List Nat :=
  ElasticCube.cast n .X a.i a.x ++ ElasticCube.cast n .Y a.j a.y ++
    ElasticCube.cast n .Z a.k a.z

/-- Finset union counts each point of intersection only once. -/
def Anchor.forced (a : Anchor) (n : Nat) : Finset Pt :=
  (a.codes n).toFinset.image (decode n)

def gridPoints (n : Nat) : Finset Pt := (range (n*n*n)).image (decode n)

/-- A candidate pool with the forced points and all their secants removed. -/
def remaining (n : Nat) (F : Finset Pt) : Finset Pt :=
  (gridPoints n \ F).filter fun p =>
    ∀ q ∈ F, ∀ r ∈ F, aligned q r p = false

/-- An alternative pool may be used if every omission is justified by a pair. -/
def BlockedOutside (n : Nat) (F U : Finset Pt) : Prop :=
  ∀ p, Inside n p → p ∉ F → p ∉ U → ∃ q ∈ F, ∃ r ∈ F, aligned q r p = true

variable {n : Nat} {a : Anchor} {S F U : Finset Pt} {B : List (List Nat)}

theorem idx_lt {p : Pt} (hp : Inside n p) : idx n p < n*n*n :=
  ElasticEnum.code_lt (ElasticEnum.code_lt hp.1 hp.2.1) hp.2.2

theorem grid_mem {p : Pt} (hp : Inside n p) : p ∈ gridPoints n :=
  mem_image.mpr ⟨idx n p, mem_range.mpr (idx_lt hp), decode_idx hp⟩

theorem remaining_cover (hs : Admissible n S) (hf : F ⊆ S) :
    S \ F ⊆ remaining n F := by
  intro p hp
  obtain ⟨hP,ho⟩ := mem_sdiff.mp hp
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨grid_mem (hs.1 p hP),ho⟩,?_⟩
  intro q hq r hr
  exact Bool.eq_false_iff.mpr (fun h => forbid hs.2 (hf hq) (hf hr) hP h)

theorem cover_of_blocked (hs : Admissible n S) (hf : F ⊆ S)
    (hb : BlockedOutside n F U) : S \ F ⊆ U := by
  intro p hp
  obtain ⟨hP,ho⟩ := mem_sdiff.mp hp
  by_contra hu
  obtain ⟨q,hq,r,hr,he⟩ := hb p (hs.1 p hP) ho hu
  exact forbid hs.2 (hf hq) (hf hr) hP he

theorem Anchor.Realized.matched (h : a.Realized n S) (hs : Admissible n S)
    (hij : a.i ≤ a.j) (hjk : a.j ≤ a.k) (hk : a.k+a.k < n) :
    a.Matched n := by
  refine ⟨hij,hjk,hk,?_⟩
  intro t ht
  have hj : a.j < n := by omega
  have hk' : a.k < n := by omega
  simp only [h.hx,h.hy,h.hz,plane_mem_iff hs,embed,
    (ElasticEnum.decode ht _).1,(ElasticEnum.decode ht _).2,
    (ElasticEnum.decode hj _).1,(ElasticEnum.decode hj _).2,
    (ElasticEnum.decode hk' _).1,(ElasticEnum.decode hk' _).2,iff_self,and_self]

theorem Anchor.Realized.codes_mem (h : a.Realized n S) (hs : Admissible n S) :
    ∀ u ∈ a.codes n, decode n u ∈ S := by
  intro u hu
  simp only [Anchor.codes,List.mem_append] at hu
  rcases hu with (hx | hy) | hz
  · exact cast_safe hs (fun t ht => (h.hx t).mp ht) _ hx
  · exact cast_safe hs (fun t ht => (h.hy t).mp ht) _ hy
  · exact cast_safe hs (fun t ht => (h.hz t).mp ht) _ hz

theorem Anchor.Realized.forced_subset (h : a.Realized n S) (hs : Admissible n S) :
    a.forced n ⊆ S := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact h.codes_mem hs u (List.mem_toFinset.mp hu)

theorem Anchor.Realized.remaining_subset (h : a.Realized n S) (hs : Admissible n S) :
    S \ a.forced n ⊆ remaining n (a.forced n) :=
  remaining_cover hs (h.forced_subset hs)

/-- Any intersection of a Z point with the forbidden XY mask eliminates
the triple immediately. This test only needs the computed rays to be sound. -/
theorem Anchor.Realized.no_cross_hit (h : a.Realized n S) (hs : Admissible n S) :
    ∀ u ∈ ElasticCube.cast n .Z a.k a.z,
      (cross (ray n) (ElasticCube.cast n .X a.i a.x)
        (ElasticCube.cast n .Y a.j a.y)).testBit u = false := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  apply cross_safe_of
  intro v hv w hw
  exact ray_safe hs
    (cast_safe hs (fun t ht => (h.hx t).mp ht) v hv)
    (cast_safe hs (fun t ht => (h.hy t).mp ht) w hw)
    (embed_mem hs ((h.hz t).mp ht))

/-- A counterexample can be normalized without changing its size, and
then its three plane records occur in the verified catalog. -/
theorem excess_normal (hs : Admissible n S) (he : n*(2*n-1) < S.card)
    (cov : ∀ T : Finset Pt, Admissible n T → ElasticCube.Covers n B T) :
    ∃ T : Finset Pt, Admissible n T ∧ T.card = S.card ∧
      ∃ a : Anchor, a.Catalogued B ∧ a.Matched n ∧ a.Realized n T := by
  obtain ⟨T,ht,heq,i,hi,j,hj,k,hk,hij,hjk,hkn⟩ :=
    ElasticCube.normalize hs (triple_lift hs he).1
  obtain ⟨x,bx,hx⟩ := cov T ht .X i hi
  obtain ⟨y,by',hy⟩ := cov T ht .Y j hj
  obtain ⟨z,bz,hz⟩ := cov T ht .Z k hk
  let b : Anchor := ⟨i,j,k,x,y,z⟩
  have hr : b.Realized n T := ⟨hx,hy,hz⟩
  exact ⟨T,ht,heq,b,⟨bx,by',bz⟩,hr.matched ht hij hjk hkn,hr⟩

theorem upper_of_anchor_bounds
    (cov : ∀ T : Finset Pt, Admissible n T → ElasticCube.Covers n B T)
    (bound : ∀ a : Anchor, a.Catalogued B → a.Matched n →
      ∀ T : Finset Pt, Admissible n T → a.forced n ⊆ T →
        T \ a.forced n ⊆ remaining n (a.forced n) → T.card ≤ n*(2*n-1)) :
    Upper n (n*(2*n-1)) := by
  intro S hs
  by_contra! he
  obtain ⟨T,ht,hcard,b,hb,hm,hr⟩ := excess_normal hs he cov
  have hle := bound b hb hm T ht (hr.forced_subset ht) (hr.remaining_subset ht)
  omega

/-! ## Optional use of row-major global indices -/

def codePool (n : Nat) (L : List Nat) : Finset Nat :=
  ((range (n*n*n)) \ L.toFinset).filter fun u =>
    (cross (ray n) L L).testBit u = false

theorem idx_decode (n u : Nat) : idx n (decode n u) = u := by
  unfold idx decode
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm (u/n/n), Nat.div_add_mod,
    Nat.mul_comm (u/n), Nat.div_add_mod]

theorem image_size (hs : Admissible n S) : (S.image (idx n)).card = S.card :=
  card_image_of_injOn fun p hp q hq => idx_inj (hs.1 p hp) (hs.1 q hq)

theorem Anchor.Realized.code_subsets (h : a.Realized n S) (hs : Admissible n S) :
    (a.codes n).toFinset ⊆ S.image (idx n) ∧
    S.image (idx n) \ (a.codes n).toFinset ⊆ codePool n (a.codes n) := by
  have hm := h.codes_mem hs
  constructor
  · intro i hi
    exact mem_image.mpr ⟨_,hm i (List.mem_toFinset.mp hi),idx_decode n i⟩
  · intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (idx_lt (hs.1 p hp)),ho⟩,
      cross_safe_of fun x hx y hy => ray_safe hs (hm x hx) (hm y hy) hp⟩

/-! ## Direct lookup from the packed planar catalog -/

/-- Physical row number to the virtual row visited by the enumerator. -/
def invRow (n r : Nat) : Nat :=
  if r ≤ (n-1)/2 then 2*((n-1)/2-r) else 2*(r-(n-1)/2)-1

theorem invRow_row (n r : Nat) (hr : r < n) : invRow n (ElasticEnum.row n r) = r := by
  unfold invRow ElasticEnum.row
  split_ifs <;> omega

theorem invRow_ok {r : Nat} (hr : r < n) :
    invRow n r < n ∧ ElasticEnum.row n (invRow n r) = r := by
  obtain ⟨u,hu,he⟩ := ElasticEnum.row_onto hr
  rw [← he,invRow_row n u hu]
  exact ⟨hu,rfl⟩

def laneBoard (n : Nat) (A : Family) (u : Nat) : List Nat :=
  ((List.range (n*n)).filter (A.atLane u)).map (ElasticEnum.slot n)

def laneBit (n : Nat) (A : Family) (u r c : Nat) : Bool :=
  A.atLane u (invRow n r*n+c)

theorem laneBit_ok (A : Family) (u : Nat) {r c : Nat} (hr : r < n) (hc : c < n) :
    laneBit n A u r c = true ↔ r*n+c ∈ laneBoard n A u := by
  obtain ⟨hlt,he⟩ := invRow_ok hr
  constructor
  · intro hm
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_range.mpr (ElasticEnum.code_lt hlt hc),hm⟩, by rw [slot_rc _ hc,he]⟩
  · intro hm
    obtain ⟨t,ht,ht'⟩ := List.mem_map.mp hm
    obtain ⟨ht,hm⟩ := List.mem_filter.mp ht
    have hn := Nat.zero_lt_of_lt hr
    have hdiv := (Nat.div_lt_iff_lt_mul hn).mpr (List.mem_range.mp ht)
    have hmod := Nat.mod_lt t hn
    have eq : invRow n (ElasticEnum.slot n t / n)*n + ElasticEnum.slot n t % n = t := by
      rw [ElasticEnum.slot, (ElasticEnum.decode hmod _).1, (ElasticEnum.decode hmod _).2,
        invRow_row n _ hdiv, Nat.mul_comm, Nat.div_add_mod]
    rw [ht', (ElasticEnum.decode hc _).1, (ElasticEnum.decode hc _).2] at eq
    rwa [laneBit,eq]

/-- A matched triple can be represented by six naturals independent of
the board contents. Only three one-dimensional intersections are read. -/
structure LaneTriple where
  i : Nat
  j : Nat
  k : Nat
  u : Nat
  v : Nat
  w : Nat

def LaneTriple.anchor (p : LaneTriple) (n : Nat) (A : Family) : Anchor :=
  ⟨p.i,p.j,p.k,laneBoard n A p.u,laneBoard n A p.v,laneBoard n A p.w⟩

def LaneTriple.matchOK (p : LaneTriple) (n : Nat) (A : Family) : Bool :=
  decide (p.u < A.w ∧ p.v < A.w ∧ p.w < A.w ∧ p.i ≤ p.j ∧ p.j ≤ p.k ∧ p.k+p.k < n)
  && (List.range n).all fun t =>
    (laneBit n A p.u p.j t == laneBit n A p.v p.i t) &&
    (laneBit n A p.u t p.k == laneBit n A p.w p.i t) &&
    (laneBit n A p.v t p.k == laneBit n A p.w t p.j)

theorem LaneTriple.matchOK_iff (p : LaneTriple) (n : Nat) (A : Family) :
    p.matchOK n A = true ↔
    p.u < A.w ∧ p.v < A.w ∧ p.w < A.w ∧ (p.anchor n A).Matched n := by
  simp only [matchOK, anchor, Anchor.Matched, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc]
  iterate 3
    apply and_congr_right'
  apply and_congr_right
  intro hij
  apply and_congr_right
  intro hjk
  apply and_congr_right
  intro hkn
  have hi : p.i < n := by omega
  have hj : p.j < n := by omega
  have hk : p.k < n := by omega
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [← laneBit_ok _ _ hj ht, ← laneBit_ok _ _ hi ht, ← laneBit_ok _ _ ht hk,
    ← laneBit_ok _ _ hi ht, ← laneBit_ok _ _ ht hk, ← laneBit_ok _ _ ht hj]
  exact and_congr Bool.eq_iff_iff (and_congr Bool.eq_iff_iff Bool.eq_iff_iff)

theorem matched_lane {A : Family} (hb : a.Catalogued (materialize n A))
    (hm : a.Matched n) :
    ∃ p : LaneTriple, p.matchOK n A = true ∧ p.anchor n A = a := by
  obtain ⟨u,hu,x⟩ := List.mem_map.mp hb.1
  obtain ⟨v,hv,y⟩ := List.mem_map.mp hb.2.1
  obtain ⟨w,hw,z⟩ := List.mem_map.mp hb.2.2
  let p : LaneTriple := ⟨a.i,a.j,a.k,u,v,w⟩
  have he : p.anchor n A = a := by
    change laneBoard n A u = a.x at x
    change laneBoard n A v = a.y at y
    change laneBoard n A w = a.z at z
    simp only [LaneTriple.anchor,p,x,y,z]
  refine ⟨p,(p.matchOK_iff n A).mpr ⟨List.mem_range.mp hu,List.mem_range.mp hv,
    List.mem_range.mp hw,?_⟩,he⟩
  rwa [he]


theorem excess_packed {A : Family} (hs : Admissible n S) (he : n*(2*n-1) < S.card)
    (cov : ∀ T : Finset Pt, Admissible n T → ElasticCube.Covers n (materialize n A) T) :
    ∃ T : Finset Pt, Admissible n T ∧ T.card = S.card ∧
      ∃ p : LaneTriple, p.matchOK n A = true ∧ (p.anchor n A).Realized n T := by
  obtain ⟨T,ht,hcard,a,hb,hm,hr⟩ := excess_normal hs he cov
  obtain ⟨p,hp,heq⟩ := matched_lane hb hm
  exact ⟨T,ht,hcard,p,hp,by rwa [heq]⟩

theorem Anchor.Realized.admissible (h : a.Realized n S) (hs : Admissible n S) :
    Admissible n (a.forced n) := by
  have hf := h.forced_subset hs
  exact ⟨fun p hp => hs.1 p (hf hp), fun x hx y hy z hz =>
    hs.2 x (hf hx) y (hf hy) z (hf hz)⟩

/-- A certificate may use any subset F of the forced set G. This allows
both a certificate common to two planes and one tailored to all three. -/
def HasDual (n b : Nat) (G : Finset Pt) : Prop :=
  ∃ F ⊆ G, ∃ U : Finset Pt, BlockedOutside n F U ∧
    ∃ (D : Nat) (I : Finset Nat) (L : Nat → Finset Pt) (y : Nat → Nat),
      (∀ i ∈ I, IsLine (L i)) ∧ dualCost D F U I L y < D*(b+1)

theorem remaining_blocked (n : Nat) (F : Finset Pt) :
    BlockedOutside n F (remaining n F) := by
  intro p hp ho hu
  by_contra! h
  apply hu
  apply mem_filter.mpr
  exact ⟨mem_sdiff.mpr ⟨grid_mem hp,ho⟩, fun q hq r hr => by
    simpa using h q hq r hr⟩

theorem HasDual.bound {b : Nat} {G : Finset Pt} (hd : HasDual n b G)
    (hs : Admissible n S) (hg : G ⊆ S) : S.card ≤ b := by
  obtain ⟨F,hf,U,hu,D,I,L,y,hl,hcost⟩ := hd
  have forced := Subset.trans hf hg
  exact dual_bound D I L y forced (cover_of_blocked hs forced hu)
    (fun i hi => line_cap hs (hl i hi)) hcost

/-- It suffices to bound only matched lane triples whose union is itself
admissible. The catalog may be supplied by `full_coverage`. -/
theorem upper_of_lane_duals {A : Family}
    (cov : ∀ T : Finset Pt, Admissible n T → ElasticCube.Covers n (materialize n A) T)
    (dual : ∀ p : LaneTriple, p.matchOK n A = true →
      Admissible n ((p.anchor n A).forced n) →
      HasDual n (n*(2*n-1)) ((p.anchor n A).forced n)) :
    Upper n (n*(2*n-1)) := by
  intro S hs
  by_contra! he
  obtain ⟨T,ht,hcard,p,hp,hr⟩ := excess_packed hs he cov
  have hle := (dual p hp (hr.admissible ht)).bound ht (hr.forced_subset ht)
  omega

end Bulk
