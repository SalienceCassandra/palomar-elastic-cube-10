module
public import Join10_344
public import Tally10R3

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_344

theorem certified : HeightProof 10 Data10.rule (fam [Data10.b10_0]) 3 4 4 :=
  proved Data10.limit3_4_4

#print axioms certified
end Bulk.Large10_344
