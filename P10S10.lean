module
public import P10S10B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T10 : Table := [b10_0]
theorem valid10 : T10.all (rightOK rule 10 10) = true :=
  validated_append v10_0 (rfl)
theorem ord10 : ordered (10*10) T10 = true := by decide +kernel
theorem width10 : width T10 = 1135 := by decide +kernel

end Bulk.Data10
