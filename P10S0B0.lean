module
public import Bridge
public import Rules10

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def b0_0 : Block := ⟨1, [
]⟩
theorem c0_0 : blockTotal 10 16 b0_0 (pairOK rule 10 0) = 45 := by decide +kernel

end Bulk.Data10
