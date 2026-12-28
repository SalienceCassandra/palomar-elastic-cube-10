module
public import Anchor

/-!
# Counting matched triples at fixed heights

The intersection of X and Y determines a binary string of length n,
as do XZ and YZ. Each single board therefore belongs to a class given
by two strings. A class triple with common keys is a Cartesian product.
The number of matches is at most the sum of these product sizes, even
when our chosen numerical coding of the strings has collisions.
-/
@[expose] public section
namespace Bulk
open Finset

abbrev TripleId := Nat × Nat × Nat

def links (n i j k : Nat) (X Y Z : Grid) : Bool :=
  (List.range n).all fun t =>
    (X (invRow n j*n+t) == Y (invRow n i*n+t)) &&
    (X (invRow n t*n+k) == Z (invRow n i*n+t)) &&
    (Y (invRow n t*n+k) == Z (invRow n t*n+j))

def tripleBox (w : Nat) : Finset TripleId :=
  range w ×ˢ (range w ×ˢ range w)

def matchesAt (n i j k : Nat) (A : Family) : Finset TripleId :=
  (tripleBox A.w).filter fun u =>
    links n i j k (A.atLane u.1) (A.atLane u.2.1) (A.atLane u.2.2) = true

variable {n i j k w : Nat} {A : Family} {u : TripleId}

theorem tripleBox_mem : u ∈ tripleBox w ↔ u.1 < w ∧ u.2.1 < w ∧ u.2.2 < w := by
  simp [tripleBox]

theorem matchesAt_mem : u ∈ matchesAt n i j k A ↔
    (u.1 < A.w ∧ u.2.1 < A.w ∧ u.2.2 < A.w) ∧
    links n i j k (A.atLane u.1) (A.atLane u.2.1) (A.atLane u.2.2) = true := by
  rw [matchesAt,mem_filter,tripleBox_mem]

theorem matchOK_mem (p : LaneTriple) :
    p.matchOK n A = true ↔
    (p.i ≤ p.j ∧ p.j ≤ p.k ∧ p.k+p.k < n) ∧
      (p.u,p.v,p.w) ∈ matchesAt n p.i p.j p.k A := by
  rw [matchesAt_mem]
  simp only [LaneTriple.matchOK,Bool.and_eq_true,decide_eq_true_eq,links,laneBit]
  exact ⟨fun h => ⟨h.1.2.2.2,⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩,
    fun h => ⟨⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2,h.1⟩,h.2.2⟩⟩

theorem links_iff {X Y Z : Grid} : links n i j k X Y Z = true ↔
    ∀ t < n, X (invRow n j*n+t) = Y (invRow n i*n+t) ∧
      X (invRow n t*n+k) = Z (invRow n i*n+t) ∧
      Y (invRow n t*n+k) = Z (invRow n t*n+j) := by
  simp [links,List.all_eq_true,and_assoc]

/-- Each function classifies a single board, without consulting either
other board. Pair components are XY,XZ for X, XY,YZ for Y, XZ,YZ for Z. -/
structure MatchKeys where
  x : Nat → Nat × Nat
  y : Nat → Nat × Nat
  z : Nat → Nat × Nat

def MatchKeys.keys (K : MatchKeys) (u : TripleId) : TripleId :=
  ((K.x u.1).1, (K.x u.1).2, (K.y u.2.1).2)

def MatchKeys.fits (K : MatchKeys) (u : TripleId) : Prop :=
  (K.x u.1).1 = (K.y u.2.1).1 ∧
  (K.x u.1).2 = (K.z u.2.2).1 ∧
  (K.y u.2.1).2 = (K.z u.2.2).2

def keyClass (w : Nat) (f : Nat → Nat × Nat) (p q : Nat) : Finset Nat :=
  (range w).filter fun t => f t = (p,q)

def MatchKeys.productCount (K : MatchKeys) (w : Nat) (t : TripleId) : Nat :=
  (keyClass w K.x t.1 t.2.1).card *
    ((keyClass w K.y t.1 t.2.2).card * (keyClass w K.z t.2.1 t.2.2).card)

theorem match_bound (K : MatchKeys) (D : Finset TripleId)
    (fit : ∀ u ∈ matchesAt n i j k A, K.fits u)
    (dom : ∀ u ∈ matchesAt n i j k A, K.keys u ∈ D) :
    (matchesAt n i j k A).card ≤ ∑ t ∈ D, K.productCount A.w t := by
  rw [card_eq_sum_card_fiberwise (f:=K.keys) (t:=D) (fun u hu => dom u hu)]
  apply sum_le_sum
  intro t _
  unfold MatchKeys.productCount
  rw [← card_product, ← card_product]
  apply card_le_card
  intro u hu
  obtain ⟨hm,rfl⟩ := mem_filter.mp hu
  obtain ⟨hx,hy,hz⟩ := (matchesAt_mem.mp hm).1
  obtain ⟨hxy,hxz,hyz⟩ := fit u hm
  apply mem_product.mpr
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hx,rfl⟩,mem_product.mpr ⟨?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_range.mpr hy,by simp [MatchKeys.keys,hxy]⟩
  · exact mem_filter.mpr ⟨mem_range.mpr hz,by simp [MatchKeys.keys,hxz,hyz]⟩

def stringKeys (n i j k : Nat) (A : Family) (code : List Bool → Nat) (b : Nat) :
    MatchKeys :=
  let row := fun u r => code ((List.range n).map fun t => A.atLane u (invRow n r*n+t)) % b
  let col := fun u c => code ((List.range n).map fun t => A.atLane u (invRow n t*n+c)) % b
  ⟨fun u => (row u j,col u k), fun v => (row v i,col v k), fun w => (row w i,col w j)⟩

theorem stringKeys_fits (code : List Bool → Nat) (b : Nat) (hu : u ∈ matchesAt n i j k A) :
    (stringKeys n i j k A code b).fits u := by
  have h := links_iff.mp (matchesAt_mem.mp hu).2
  simp only [MatchKeys.fits,stringKeys]
  refine ⟨?_,?_,?_⟩
  · exact congrArg (fun xs => code xs % b)
      (List.map_congr_left fun t ht => (h t (List.mem_range.mp ht)).1)
  · exact congrArg (fun xs => code xs % b)
      (List.map_congr_left fun t ht => (h t (List.mem_range.mp ht)).2.1)
  · exact congrArg (fun xs => code xs % b)
      (List.map_congr_left fun t ht => (h t (List.mem_range.mp ht)).2.2)

/-- A numerical bound from any coding of intersection strings. For full
rows and columns a perfect code uses just n(n-1)/2 keys. -/
theorem stringKeys_bound (n i j k : Nat) (A : Family) (code : List Bool → Nat)
    {b : Nat} (hb : 0 < b) :
    (matchesAt n i j k A).card ≤
      ∑ t ∈ tripleBox b, (stringKeys n i j k A code b).productCount A.w t := by
  apply match_bound _ _ (fun _ hu => stringKeys_fits code b hu)
  intro u _
  exact tripleBox_mem.mpr ⟨Nat.mod_lt _ hb,Nat.mod_lt _ hb,Nat.mod_lt _ hb⟩

end Bulk
