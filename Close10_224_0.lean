module
public import Assemble
public import Match10_224_0
import Select10_224_0
import Check10_224_0
import Lines10

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_224_0
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

theorem bound_block : BlockBound 10 2 2 4 block := by
  refine routed_block (by decide : 0 < 24) rejectValid complete_mask routed cuts selections ?_
  intro t ht S hs hf hu
  exact Weights10_224_0.bound Inc10.valid ht hf hu (fun a _ => Inc10.cap hs a)

end Bulk.Large10_224_0

#print axioms Bulk.Large10_224_0.bound_block
