module
public import Reject
public import Match10_000_14

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_000_14
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

noncomputable def bad : RejectList := [
]

noncomputable def dead : Nat := hexNat% "0"

theorem rejectValid : validRejects 10 bad = true := by decide +kernel
theorem rejectEq : rejected 10 bad (fixed 10 0 0 0 block) = dead := by decide +kernel

end Bulk.Large10_000_14
