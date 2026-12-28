module
public import P10S8B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T8 : Table := [b8_0]
theorem valid8 : T8.all (rightOK rule 10 8) = true :=
  validated_append v8_0 (rfl)
theorem ord8 : ordered (10*8) T8 = true := by decide +kernel
theorem size8 : within 16 T8 = true := by decide +kernel
theorem cost8 : total 10 16 T8 (pairOK rule 10 8) = 1135 :=
  next_append c8_0 (total_nil 10 16 (pairOK rule 10 8))
theorem width8 : width T8 = 1981 := by decide +kernel

end Bulk.Data10
