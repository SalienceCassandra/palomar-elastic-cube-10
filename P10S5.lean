module
public import P10S5B0
public import P10S5B2
public import P10S5B4
public import P10S5B6
public import P10S5B8
public import P10S5B10
public import P10S5B12
public import P10S5B14

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false

def T5 : Table := [b5_0, b5_1, b5_2, b5_3, b5_4, b5_5, b5_6, b5_7, b5_8, b5_9, b5_10, b5_11, b5_12, b5_13, b5_14, b5_15]
theorem valid5 : T5.all (rightOK rule 10 5) = true :=
  validated_append v5_0 (validated_append v5_1 (validated_append v5_2 (validated_append v5_3 (validated_append v5_4 (validated_append v5_5 (validated_append v5_6 (validated_append v5_7 (validated_append v5_8 (validated_append v5_9 (validated_append v5_10 (validated_append v5_11 (validated_append v5_12 (validated_append v5_13 (validated_append v5_14 (validated_append v5_15 (rfl))))))))))))))))
theorem ord5 : ordered (10*5) T5 = true := by decide +kernel
theorem size5 : within 16 T5 = true := by decide +kernel
theorem cost5 : total 10 16 T5 (pairOK rule 10 5) = 210541 :=
  next_append c5_0 (next_append c5_1 (next_append c5_2 (next_append c5_3 (next_append c5_4 (next_append c5_5 (next_append c5_6 (next_append c5_7 (next_append c5_8 (next_append c5_9 (next_append c5_10 (next_append c5_11 (next_append c5_12 (next_append c5_13 (next_append c5_14 (next_append c5_15 (total_nil 10 16 (pairOK rule 10 5)))))))))))))))))
theorem width5 : width T5 = 1022534 := by decide +kernel

end Bulk.Data10
