module
public import Forced

/-!
Every point lists the lines charging it. We only need to check the
incidences which actually occur. For each line number, the first two
sites determine a real affine line containing the indicated points.
-/
@[expose] public section
namespace Bulk
open ElasticCube Finset

def det (a b c x y z : Nat) : Bool :=
  (a*y+b*z+c*x == a*z+b*x+c*y)

def through (a b c : Pt) : Bool :=
  (a.x != b.x || a.y != b.y || a.z != b.z) &&
  det a.x b.x c.x a.y b.y c.y && det a.x b.x c.x a.z b.z c.z &&
  det a.y b.y c.y a.z b.z c.z

private theorem shear {a b c x y z : Nat} (h : det a b c x y z = true) :
    ((z:ℝ)-x)*(b-a:ℝ) = ((c:ℝ)-a)*(y-x:ℝ) := by
  have e : (a:ℝ)*y+b*z+c*x = (a:ℝ)*z+b*x+c*y := by exact_mod_cast eq_of_beq h
  linear_combination e

private theorem ratio {a b c : Nat} {x y z : Nat} (hb : a ≠ b)
    (h : ((z:ℝ)-x)*(b-a:ℝ) = ((c:ℝ)-a)*(y-x:ℝ)) :
    (z:ℝ)-x = ((c:ℝ)-a)/((b:ℝ)-a) * ((y:ℝ)-x) := by
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hb.symm : (b:ℝ) ≠ a))]
  exact h

theorem through_sound {a b c : Pt} (h : through a b c = true) : OnLine a b c := by
  simp only [through,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
  rcases h with ⟨⟨⟨hh,xy⟩,xz⟩,yz⟩
  rcases hh with (hx|hy)|hz
  · exact ⟨_,ratio hx rfl,ratio hx (shear xy),ratio hx (shear xz)⟩
  · exact ⟨_,ratio hy (shear xy).symm,ratio hy rfl,ratio hy (shear yz)⟩
  · exact ⟨_,ratio hz (shear xz).symm,ratio hz (shear yz).symm,ratio hz rfl⟩

private theorem reroot {a b p q r : Pt}
    (hp : OnLine a b p) (hq : OnLine a b q) (hr : OnLine a b r)
    (hne : p ≠ q) : OnLine p q r := by
  obtain ⟨u,h₁,h₂,h₃⟩ := hp
  obtain ⟨v,k₁,k₂,k₃⟩ := hq
  obtain ⟨w,l₁,l₂,l₃⟩ := hr
  have hv : v-u ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    subst v
    have hx : p.x = q.x := by exact_mod_cast sub_left_inj.mp (h₁.trans k₁.symm)
    have hy : p.y = q.y := by exact_mod_cast sub_left_inj.mp (h₂.trans k₂.symm)
    have hz : p.z = q.z := by exact_mod_cast sub_left_inj.mp (h₃.trans k₃.symm)
    cases p; cases q; simp_all
  have step : ∀ x y t d e : ℝ, t - x = u*(y-x) → d - x = v*(y-x) →
      e-x = w*(y-x) → e-t = (w-u)/(v-u)*(d-t) := by
    intro x y t d e hu hv' hw
    rw [div_mul_eq_mul_div,eq_div_iff hv]
    linear_combination (v-u)*hw - (w-u)*hv' + (w-v)*hu
  exact ⟨_,step _ _ _ _ _ h₁ k₁ l₁,step _ _ _ _ _ h₂ k₂ l₂,step _ _ _ _ _ h₃ k₃ l₃⟩

def lineSet (N : Nat) (H : Nat → List Nat) (i : Nat) : Finset Nat :=
  (range N).filter fun p => i ∈ H p

def atPoint (n M degree : Nat) (H : Nat → List Nat) (ends : Nat → Nat × Nat) (p : Nat) :=
  let ids := H p
  decide (ids.Nodup ∧ ids.length ≤ degree) &&
    ids.all fun i => decide (i < M) && through (decode n (ends i).1)
      (decode n (ends i).2) (decode n p)

def scan (n M degree : Nat) (H : Nat → List Nat) (ends : Nat → Nat × Nat) (s a : Nat) : Bool :=
  (List.range a).all fun j => atPoint n M degree H ends (s+j)

variable {n M degree s a b : Nat} {H : Nat → List Nat} {ends : Nat → Nat × Nat}

theorem scan_append (h₁ : scan n M degree H ends s a = true)
    (h₂ : scan n M degree H ends (s+a) b = true) :
    scan n M degree H ends s (a+b) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hlt := List.mem_range.mp hj
  by_cases hh : j < a
  · exact List.all_eq_true.mp h₁ j (List.mem_range.mpr hh)
  · have h := List.all_eq_true.mp h₂ (j-a) (List.mem_range.mpr (by omega))
    rwa [show s+a+(j-a) = s+j by omega] at h

theorem scan_hit (h : scan n M degree H ends 0 (n*n*n) = true)
    {p : Nat} (hp : p < n*n*n) :
    (H p).Nodup ∧ (H p).length ≤ degree ∧
      ∀ i ∈ H p, i < M ∧ OnLine (decode n (ends i).1) (decode n (ends i).2) (decode n p) := by
  have e := List.all_eq_true.mp h p (List.mem_range.mpr hp)
  simp only [Nat.zero_add, atPoint, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
  exact ⟨e.1.1, e.1.2, fun i hi => ⟨(e.2 i hi).1,through_sound (e.2 i hi).2⟩⟩

theorem scan_inc (h : scan n M degree H ends 0 (n*n*n) = true) :
    ∀ p < n*n*n, (H p).Nodup ∧ (H p).length ≤ degree ∧
      (H p).toFinset = (range M).filter (fun i => p ∈ lineSet (n*n*n) H i) := by
  intro p hp
  obtain ⟨x,y,z⟩ := scan_hit h hp
  refine ⟨x,y,?_⟩
  ext i
  simp only [List.mem_toFinset,mem_filter,mem_range,lineSet]
  exact ⟨fun hi => ⟨(z i hi).1,hp,hi⟩, fun hi => hi.2.2⟩

theorem scan_capacity (h : scan n M degree H ends 0 (n*n*n) = true)
    {S : Finset Pt} (hs : Admissible n S) (i : Nat) :
    (S.image (idx n) ∩ lineSet (n*n*n) H i).card ≤ 2 := by
  let L := lineSet (n*n*n) H i
  have site : ∀ t ∈ S.image (idx n) ∩ L, decode n t ∈ S ∧
      OnLine (decode n (ends i).1) (decode n (ends i).2) (decode n t) := by
    intro t ht
    obtain ⟨hm,hl⟩ := mem_inter.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    refine ⟨by rwa [decode_idx (hs.1 p hp)],?_⟩
    exact ((scan_hit h (idx_lt (hs.1 p hp))).2.2 i (mem_filter.mp hl).2).2
  have inj : Function.Injective (decode n) := fun x y e => by
    simpa only [idx_decode] using congrArg (idx n) e
  apply Nat.le_of_not_lt
  intro hc
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp hc
  have hp' := site _ hp
  have hq' := site _ hq
  have hr' := site _ hr
  exact hs.2 _ hp'.1 _ hq'.1 _ hr'.1 (fun e => pq (inj e)) (fun e => pr (inj e)) (fun e => qr (inj e))
    (reroot hp'.2 hq'.2 hr'.2 (fun e => pq (inj e)))

end Bulk
