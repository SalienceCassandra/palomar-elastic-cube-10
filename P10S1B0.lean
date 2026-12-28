module
public import Bridge
public import Rules10

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def b1_0 : Block := ⟨45, [
0x1ff,
0x1fe01,
0xfe0202,
0x3f020404,
0x7c1040808,
0x7842081010,
0x38884102020,
0xc9108204040,
0x152210408080,
0x1a4420810100]⟩
theorem v1_0 : rightOK rule 10 1 b1_0 = true := by decide +kernel
theorem c1_0 : blockTotal 10 16 b1_0 (pairOK rule 10 1) = 2025 := by decide +kernel

end Bulk.Data10
