module
public import Join10_001
public import Tally10R0

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_001

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 0 0 1 :=
  proved Data10.limit0_0_1

#print axioms certified
end Bulk.Large10_001
