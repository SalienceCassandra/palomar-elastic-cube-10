module
public import P10S3B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T3 : Table := [b3_0]
theorem valid3 : T3.all (rightOK rule 10 3) = true :=
  validated_append v3_0 (rfl)
theorem ord3 : ordered (10*3) T3 = true := by decide +kernel
theorem size3 : within 16 T3 = true := by decide +kernel
theorem cost3 : total 10 16 T3 (pairOK rule 10 3) = 623846 :=
  next_append c3_0 (total_nil 10 16 (pairOK rule 10 3))
theorem width3 : width T3 = 57612 := by decide +kernel

end Bulk.Data10
