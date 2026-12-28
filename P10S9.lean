module
public import P10S9B0

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T9 : Table := [b9_0]
theorem valid9 : T9.all (rightOK rule 10 9) = true :=
  validated_append v9_0 (rfl)
theorem ord9 : ordered (10*9) T9 = true := by decide +kernel
theorem size9 : within 16 T9 = true := by decide +kernel
theorem cost9 : total 10 16 T9 (pairOK rule 10 9) = 1135 :=
  next_append c9_0 (total_nil 10 16 (pairOK rule 10 9))
theorem width9 : width T9 = 1135 := by decide +kernel

end Bulk.Data10
