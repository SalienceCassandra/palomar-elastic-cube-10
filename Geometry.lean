module
public import Proof
public import Stage

/-!
# From packed grids to lattice planes

The search visits physical rows in the order `ElasticEnum.row`.
Every pair in the rule list must indeed form a forbidden collinear
triple with its target. No completeness assumption about these lists
is needed. A complete family for these rules covers every actual full
coordinate plane of an admissible set.
-/

@[expose] public section
namespace Bulk
open Finset

def SoundRules (n : Nat) (R : Rules) : Prop :=
  ∀ t < n*n, ∀ z ∈ R t, ElasticCube.aligned
    (ElasticCube.decode n (ElasticEnum.slot n z.1))
    (ElasticCube.decode n (ElasticEnum.slot n z.2))
    (ElasticCube.decode n (ElasticEnum.slot n t)) = true

def virtualPlane (n : Nat) (Q : Finset Nat) : Grid :=
  fun t => decide (ElasticEnum.slot n t ∈ Q)

def materialize (n : Nat) (A : Family) : List (List Nat) :=
  (List.range A.w).map fun i =>
    ((List.range (n*n)).filter (A.atLane i)).map (ElasticEnum.slot n)

variable {n a b c r u : Nat} {Q : Finset Nat} {R : Rules}

theorem virtualPlane_test {t : Nat} :
    virtualPlane n Q t = true ↔ ElasticEnum.slot n t ∈ Q := by
  simp [virtualPlane]

theorem slot_rc (r : Nat) (hc : c < n) :
    ElasticEnum.slot n (r*n+c) = ElasticEnum.row n r * n + c := by
  unfold ElasticEnum.slot
  rw [(ElasticEnum.decode hc r).1, (ElasticEnum.decode hc r).2]

theorem slot_back (hn : 0 < n) (hu : u / n = ElasticEnum.row n r) :
    ElasticEnum.slot n (r*n+u%n) = u := by
  rw [slot_rc _ (Nat.mod_lt _ hn), ← hu, Nat.mul_comm, Nat.div_add_mod]

theorem slot_onto (hn : 0 < n) (hu : u < n*n) :
    ∃ t < n*n, ElasticEnum.slot n t = u := by
  obtain ⟨r, hr, he⟩ := ElasticEnum.row_onto ((Nat.div_lt_iff_lt_mul hn).mpr hu)
  exact ⟨r*n+u%n, ElasticEnum.code_lt hr (Nat.mod_lt _ hn), slot_back hn he.symm⟩

theorem virtualPlane_card (hn : 0 < n) (Q : Finset Nat) (r : Nat) :
    (places n (virtualPlane n Q) r).card =
      (Q.filter (fun k => k / n = ElasticEnum.row n r)).card := by
  let S := Q.filter (fun k => k / n = ElasticEnum.row n r)
  have he : places n (virtualPlane n Q) r = S.image (fun k => k % n) := by
    ext c
    constructor
    · intro hc
      obtain ⟨hl, hm⟩ := mem_filter.mp hc
      have hc' := mem_range.mp hl
      rw [virtualPlane_test, slot_rc _ hc'] at hm
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hm,(ElasticEnum.decode hc' _).1⟩,
        (ElasticEnum.decode hc' _).2⟩
    · intro hc
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      obtain ⟨hq,he⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt k hn),
        virtualPlane_test.mpr (by rwa [slot_back hn he])⟩
  rw [he]
  apply card_image_of_injOn
  intro x hx y hy heq
  have h1 := slot_back hn (mem_filter.mp hx).2
  have h2 := slot_back hn (mem_filter.mp hy).2
  change x % n = y % n at heq
  rw [heq] at h1
  exact h1.symm.trans h2

theorem virtualPlane_room (hn : 0 < n)
    (hb : ∀ u ∈ Q, u < n*n)
    (hr : ∀ r < n, (places n (virtualPlane n Q) r).card = 2)
    (hc : ∀ c < n, (Q.filter (fun k => k % n = c)).card = 2) :
    Room n (openAt R n n (virtualPlane n Q)) := by
  constructor
  · intro r h
    obtain ⟨a,ha,b,hb,hab,he⟩ := pair_exists (hr r h)
    have ha' : a ∈ places n (virtualPlane n Q) r := by simp [he]
    have hb' : b ∈ places n (virtualPlane n Q) r := by simp [he]
    refine ⟨a,ha,b,hb,hab,?_,?_⟩
    · simpa [openAt,h] using (mem_filter.mp ha').2
    · simpa [openAt,h] using (mem_filter.mp hb').2
  · intro c h
    obtain ⟨x,y,hne,he⟩ := card_eq_two.mp (hc c h)
    have hx : x ∈ Q.filter (fun k => k % n = c) := by simp [he]
    have hy : y ∈ Q.filter (fun k => k % n = c) := by simp [he]
    obtain ⟨hx,xc⟩ := mem_filter.mp hx
    obtain ⟨hy,yc⟩ := mem_filter.mp hy
    obtain ⟨a,ha,xa⟩ := ElasticEnum.row_onto ((Nat.div_lt_iff_lt_mul hn).mpr (hb x hx))
    obtain ⟨b,hb,yb⟩ := ElasticEnum.row_onto ((Nat.div_lt_iff_lt_mul hn).mpr (hb y hy))
    have ex := slot_back hn xa.symm
    have ey := slot_back hn yb.symm
    rw [xc] at ex
    rw [yc] at ey
    have hab : a ≠ b := by
      rintro rfl
      exact hne (ex.symm.trans ey)
    have ha' : openAt R n n (virtualPlane n Q) a c := by
      simpa [openAt,ha,virtualPlane_test,ex] using hx
    have hb' : openAt R n n (virtualPlane n Q) b c := by
      simpa [openAt,hb,virtualPlane_test,ey] using hy
    rcases lt_or_gt_of_ne hab with hl | hg
    · exact ⟨a,ha,b,hb,hl,ha',hb'⟩
    · exact ⟨b,hb,a,ha,hg,hb',ha'⟩

variable {S : Finset ElasticCube.Pt} {axis : ElasticCube.Axis} {i t : Nat}

theorem virtualPlane_mem (hs : ElasticCube.Admissible n S)
    (ht : virtualPlane n (ElasticCube.plane n S axis i) t = true) :
    ElasticCube.decode n (ElasticEnum.slot n t) ∈
      (ElasticCube.slice S axis i).image (ElasticCube.flatPt axis) := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (virtualPlane_test.mp ht)
  rw [← he, ElasticCube.decode_slot (hs.1 p (mem_filter.mp hp).1)]
  exact mem_image_of_mem _ hp

theorem full_good (hn : 0 < n) (hr : SoundRules n R) (hs : ElasticCube.Admissible n S)
    (hi : i ∈ ElasticCube.full n S axis) :
    Good R n n (virtualPlane n (ElasticCube.plane n S axis i)) := by
  have rows : ∀ r < n, (places n (virtualPlane n (ElasticCube.plane n S axis i)) r).card = 2 := by
    intro r h
    rw [virtualPlane_card hn]
    exact ElasticCube.plane_row_eq_two hs hi (ElasticEnum.row_lt h)
  refine ⟨rows, ?_, virtualPlane_room hn (fun _ hx => ElasticCube.plane_lt hs hx)
    rows (fun _ hc => ElasticCube.plane_col_eq_two hs hi hc)⟩
  intro r hr' c hc ht z hz _ _ hx hy
  exact ElasticCube.forbid (ElasticCube.flat_admissible hs axis i).2
    (virtualPlane_mem hs hx) (virtualPlane_mem hs hy) (virtualPlane_mem hs ht)
    (hr _ (ElasticEnum.code_lt hr' hc) z hz)

theorem full_coverage {n : Nat} {R : Rules} {A : Family} (hn : 0 < n)
    (hr : SoundRules n R) (cov : Bulk.Covers R n n A) {S : Finset ElasticCube.Pt}
    (hs : ElasticCube.Admissible n S) : ElasticCube.Covers n (materialize n A) S := by
  intro a i hi
  obtain ⟨j,hj,he⟩ := cov _ (full_good hn hr hs hi)
  refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  intro u
  constructor
  · intro hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨lt,hm⟩ := List.mem_filter.mp ht
    apply virtualPlane_test.mp
    rwa [he _ (List.mem_range.mp lt)]
  · intro hu
    obtain ⟨t,ht,hslot⟩ := slot_onto hn (ElasticCube.plane_lt hs hu)
    refine List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_range.mpr ht, ?_⟩,hslot⟩
    rw [← he t ht,virtualPlane_test,hslot]
    exact hu

end Bulk
