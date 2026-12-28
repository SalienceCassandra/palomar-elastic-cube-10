module
public import P10S1B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T1 : Table := [b1_0]
theorem valid1 : T1.all (rightOK rule 10 1) = true :=
  validated_append v1_0 (rfl)
theorem ord1 : ordered (10*1) T1 = true := by decide +kernel
theorem size1 : within 16 T1 = true := by decide +kernel
theorem cost1 : total 10 16 T1 (pairOK rule 10 1) = 2025 :=
  next_append c1_0 (total_nil 10 16 (pairOK rule 10 1))
theorem width1 : width T1 = 45 := by decide +kernel

end Bulk.Data10
