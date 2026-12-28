module
public import Join10_111
public import Tally10R1

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_111

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 1 1 1 :=
  proved Data10.limit1_1_1

#print axioms certified
end Bulk.Large10_111
