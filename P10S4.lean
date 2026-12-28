module
public import P10S4B0
public import P10S4B2
public import P10S4B4
public import P10S4B6
public import P10S4B8

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T4 : Table := [b4_0, b4_1, b4_2, b4_3, b4_4, b4_5, b4_6, b4_7, b4_8, b4_9]
theorem valid4 : T4.all (rightOK rule 10 4) = true :=
  validated_append v4_0 (validated_append v4_1 (validated_append v4_2 (validated_append v4_3 (validated_append v4_4 (validated_append v4_5 (validated_append v4_6 (validated_append v4_7 (validated_append v4_8 (validated_append v4_9 (rfl))))))))))
theorem ord4 : ordered (10*4) T4 = true := by decide +kernel
theorem size4 : within 16 T4 = true := by decide +kernel
theorem cost4 : total 10 16 T4 (pairOK rule 10 4) = 1022534 :=
  next_append c4_0 (next_append c4_1 (next_append c4_2 (next_append c4_3 (next_append c4_4 (next_append c4_5 (next_append c4_6 (next_append c4_7 (next_append c4_8 (next_append c4_9 (total_nil 10 16 (pairOK rule 10 4)))))))))))
theorem width4 : width T4 = 623846 := by decide +kernel

end Bulk.Data10
