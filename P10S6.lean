module
public import P10S6B0
public import P10S6B2

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T6 : Table := [b6_0, b6_1, b6_2, b6_3]
theorem valid6 : T6.all (rightOK rule 10 6) = true :=
  validated_append v6_0 (validated_append v6_1 (validated_append v6_2 (validated_append v6_3 (rfl))))
theorem ord6 : ordered (10*6) T6 = true := by decide +kernel
theorem size6 : within 16 T6 = true := by decide +kernel
theorem cost6 : total 10 16 T6 (pairOK rule 10 6) = 23981 :=
  next_append c6_0 (next_append c6_1 (next_append c6_2 (next_append c6_3 (total_nil 10 16 (pairOK rule 10 6)))))
theorem width6 : width T6 = 210541 := by decide +kernel

end Bulk.Data10
