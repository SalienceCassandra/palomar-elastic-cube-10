module
public import Join10_011
public import Tally10R0

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_011

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 0 1 1 :=
  proved Data10.limit0_1_1

#print axioms certified
end Bulk.Large10_011
