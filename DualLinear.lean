module
public import DualBudget

/-! Evaluate the same packed dual inequality while traversing the point
lists sequentially. Replacing indexed lookups is a proved equality. -/
@[expose] public section
namespace Bulk.DualPack

theorem map_getD_range {α : Type*} (xs : List α) (zero : α) (N : Nat) (hlen : xs.length = N) :
    (List.range N).map (fun i => xs.getD i zero) = xs := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi']
    rfl

def linearCheck (C : Config) (W : Nat → Nat) (hs : List (List Nat)) (fs us : List Nat) : Bool :=
  let charges := hs.map (fun h => sumAt h W)
  let extra := (List.zipWith (fun u q => select C.b C.m u
    (subtract C.k C.m (C.D * mono C.b C.m) q)) us charges).sum
  let credit := (List.zipWith (fun f q => select C.b C.m f q) fs charges).sum
  let forced := (fs.map (fun f => f &&& mono C.b C.m)).sum
  let cost := C.D * forced + 2 * sumAt (List.range C.M) W + extra
  let limit := C.D * (C.bound+1) * mono C.b C.m + credit
  weightsOK C W && strict C.k C.m cost limit

theorem linearCheck_eq {C : Config} {W A U : Nat → Nat} {H : Nat → List Nat}
    {hs : List (List Nat)} {fs us : List Nat}
    (lines : (List.range C.N).map H = hs) (forced : (List.range C.N).map A = fs)
    (optional : (List.range C.N).map U = us) :
    check C W H A U = linearCheck C W hs fs us := by
  rw [← lines,← forced,← optional]
  simp only [check, costs, limits, demandAt, linearCheck, sumAt, List.map_map,
    List.zipWith_map, List.zipWith_self, Function.comp_def]

end Bulk.DualPack
