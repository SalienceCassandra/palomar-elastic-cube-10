module
public import P10S7B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T7 : Table := [b7_0]
theorem valid7 : T7.all (rightOK rule 10 7) = true :=
  validated_append v7_0 (rfl)
theorem ord7 : ordered (10*7) T7 = true := by decide +kernel
theorem size7 : within 16 T7 = true := by decide +kernel
theorem cost7 : total 10 16 T7 (pairOK rule 10 7) = 1981 :=
  next_append c7_0 (total_nil 10 16 (pairOK rule 10 7))
theorem width7 : width T7 = 23981 := by decide +kernel

end Bulk.Data10
