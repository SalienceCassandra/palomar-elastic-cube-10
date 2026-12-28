module
public import Accept10
public import P10S0
public import P10S1
public import P10S2
public import P10S3
public import P10S4
public import P10S5
public import P10S6
public import P10S7
public import P10S8
public import P10S9
public import P10S10

@[expose] public section
namespace Bulk.Data10
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem cover0 : Covers rule 10 0 (fam T0) := start
theorem cover1 : Covers rule 10 1 (fam T1) :=
  row_step (level:=16) cover0 valid1 ord1 size0 (by rw [cost0, width1])
theorem cover2 : Covers rule 10 2 (fam T2) :=
  row_step (level:=16) cover1 valid2 ord2 size1 (by rw [cost1, width2])
theorem cover3 : Covers rule 10 3 (fam T3) :=
  row_step (level:=16) cover2 valid3 ord3 size2 (by rw [cost2, width3])
theorem cover4 : Covers rule 10 4 (fam T4) :=
  row_step (level:=16) cover3 valid4 ord4 size3 (by rw [cost3, width4])
theorem cover5 : Covers rule 10 5 (fam T5) :=
  row_step (level:=16) cover4 valid5 ord5 size4 (by rw [cost4, width5])
theorem cover6 : Covers rule 10 6 (fam T6) :=
  row_step (level:=16) cover5 valid6 ord6 size5 (by rw [cost5, width6])
theorem cover7 : Covers rule 10 7 (fam T7) :=
  row_step (level:=16) cover6 valid7 ord7 size6 (by rw [cost6, width7])
theorem cover8 : Covers rule 10 8 (fam T8) :=
  row_step (level:=16) cover7 valid8 ord8 size7 (by rw [cost7, width8])
theorem cover9 : Covers rule 10 9 (fam T9) :=
  row_step (level:=16) cover8 valid9 ord9 size8 (by rw [cost8, width9])
theorem cover10 : Covers rule 10 10 (fam T10) :=
  row_step (level:=16) cover9 valid10 ord10 size9 (by rw [cost9, width10])

def boards : List (List Nat) := materialize 10 (fam T10)

theorem complete {S : Finset ElasticCube.Pt} (hs : ElasticCube.Admissible 10 S) :
    ElasticCube.Covers 10 boards S :=
  full_coverage (by decide) sound cover10 hs

theorem count : boards.length = 1135 := by
  simpa [boards,materialize,fam] using width10

#print axioms complete
#print axioms count

end Bulk.Data10
