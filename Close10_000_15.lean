module
public import Assemble
public import Match10_000_15
import Select10_000_15
import Check10_000_15
import Lines10

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_000_15
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

theorem bound_block : BlockBound 10 0 0 0 block := by
  refine routed_block (by decide : 0 < 24) rejectValid complete_mask routed cuts selections ?_
  intro t ht S hs hf hu
  exact Weights10_000_15.bound Inc10.valid ht hf hu (fun a _ => Inc10.cap hs a)

end Bulk.Large10_000_15

#print axioms Bulk.Large10_000_15.bound_block
