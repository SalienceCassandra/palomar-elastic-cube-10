module
public import Join10_123
public import Tally10R1

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_123

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 1 2 3 :=
  proved Data10.limit1_2_3

#print axioms certified
end Bulk.Large10_123
