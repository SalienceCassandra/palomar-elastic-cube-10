module
public import Join10_333
public import Tally10R3

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_333

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 3 3 3 :=
  proved Data10.limit3_3_3

#print axioms certified
end Bulk.Large10_333
