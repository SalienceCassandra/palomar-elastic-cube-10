module
public import P10S0B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T0 : Table := [b0_0]
theorem size0 : within 16 T0 = true := by decide +kernel
theorem cost0 : total 10 16 T0 (pairOK rule 10 0) = 45 :=
  next_append c0_0 (total_nil 10 16 (pairOK rule 10 0))
theorem width0 : width T0 = 1 := by decide +kernel

end Bulk.Data10
