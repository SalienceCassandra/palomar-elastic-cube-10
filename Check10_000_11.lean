module
public import DualLinear
public import Weights10_000_11
public import FlatInc10

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Weights10_000_11
open DualPack

noncomputable def C : Config := ⟨23,8192,1000,1840,63,190,63,25⟩

theorem fits : Fits C := by unfold Fits; decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

theorem accepted : DualPack.check C W Inc10.H F U = true := by
  unfold F U
  rw [linearCheck_eq Inc10.flatten_eq
    (map_getD_range forced 0 C.N (by decide +kernel))
    (map_getD_range free 0 C.N (by decide +kernel))]
  decide +kernel

theorem bound {L : Nat → Finset Nat} (inc : Incidence C Inc10.H L)
    {j : Nat} (hj : j < 8192) {S : Finset Nat} (hf : support C F j ⊆ S)
    (hu : S \ support C F j ⊆ support C U j)
    (cap : ∀ i < 1840, (S ∩ L i).card ≤ 2) : S.card ≤ 190 :=
  check_bound fits inc accepted hj hf hu cap

end Bulk.Weights10_000_11
