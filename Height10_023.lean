module
public import Join10_023
public import Tally10R0

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_023

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 0 2 3 :=
  proved Data10.limit0_2_3

#print axioms certified
end Bulk.Large10_023
