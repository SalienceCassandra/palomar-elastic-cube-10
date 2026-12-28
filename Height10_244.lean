module
public import Join10_244
public import Tally10R2

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_244

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 2 4 4 :=
  proved Data10.limit2_4_4

#print axioms certified
end Bulk.Large10_244
