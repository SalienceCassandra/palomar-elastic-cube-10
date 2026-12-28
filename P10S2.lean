module
public import P10S2B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T2 : Table := [b2_0]
theorem valid2 : T2.all (rightOK rule 10 2) = true :=
  validated_append v2_0 (rfl)
theorem ord2 : ordered (10*2) T2 = true := by decide +kernel
theorem size2 : within 16 T2 = true := by decide +kernel
theorem cost2 : total 10 16 T2 (pairOK rule 10 2) = 57612 :=
  next_append c2_0 (total_nil 10 16 (pairOK rule 10 2))
theorem width2 : width T2 = 2025 := by decide +kernel

end Bulk.Data10
