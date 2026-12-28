module
public import Assemble

/-! Check forced and optional masks on short, consecutive intervals. -/
@[expose] public section
namespace Bulk
open ElasticCube

def selectorSlice (s a : Nat) (f : Nat → Nat) (xs : List Nat) : Bool :=
  ((List.range a).map (fun t => f (s+t)) == (xs.drop s).take a)

def selectorRange (s a : Nat) (f : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ j < a, xs.getD (s+j) 0 = f (s+j)

variable {s a b u v : Nat} {f : Nat → Nat} {xs : List Nat}

theorem selectorSlice_ok (h : selectorSlice s a f xs = true) : selectorRange s a f xs := by
  intro j hj
  have eq := congrArg (fun x : List Nat => x[j]?) (eq_of_beq h)
  simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_take,
    List.getElem?_drop, hj, ite_true, Option.map_some] at eq
  rw [List.getD_eq_getElem?_getD, ← eq]
  rfl

theorem selectorJoin (left : selectorRange s a f xs) (right : selectorRange u b f xs)
    (e₁ : s+a = u) (e₂ : a+b = v) : selectorRange s v f xs := by
  intro j hj
  by_cases h : j < a
  · exact left _ h
  · have e := right (j-a) (by omega)
    rwa [show u+(j-a)=s+j by omega] at e

theorem selectorAll {n i j k live : Nat} {X Y Z : Nat → Nat} {R : Rules}
    {fs us : List Nat} {m : Nat}
    (hf : selectorRange 0 m (forcedMask n i j k X Y Z) fs)
    (hu : selectorRange 0 m (optionalMask n i j k live R (forcedMask n i j k X Y Z)) us)
    (e : n*n*n = m) :
    selectionsOK n i j k live X Y Z R (fun t => fs.getD t 0) (fun t => us.getD t 0) = true := by
  subst m
  simp only [selectionsOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro t ht
  simpa only [Nat.zero_add] using And.intro (hf t ht) (hu t ht)

end Bulk
