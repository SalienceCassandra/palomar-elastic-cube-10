module
public import RollingOrder
public import Close10_001_0
public import Close10_001_1
public import Close10_001_2
public import Close10_001_3

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_001
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def table : Table := [Large10_001_0.block, Large10_001_1.block, Large10_001_2.block, Large10_001_3.block]

theorem count : width table = 59301 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 0 0 1) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_001_0.valid, Large10_001_1.valid, Large10_001_2.valid, Large10_001_3.valid, Bool.and_true]

private theorem bridge0 : separated Large10_001_0.block [Large10_001_1.block] = true := by decide +kernel
private theorem bridge1 : separated Large10_001_1.block [Large10_001_2.block] = true := by decide +kernel
private theorem bridge2 : separated Large10_001_2.block [Large10_001_3.block] = true := by decide +kernel
theorem sorted : ordered 300 table = true :=
  orderedPair Large10_001_0.sorted bridge0 (orderedPair Large10_001_1.sorted bridge1 (orderedPair Large10_001_2.sorted bridge2 (Large10_001_3.sorted)))

theorem bounded : ∀ b ∈ table, BlockBound 10 0 0 1 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Large10_001_0.bound_block
  · exact Large10_001_1.bound_block
  · exact Large10_001_2.bound_block
  · exact Large10_001_3.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 0 0 1 A).card ≤ 59301) :
    HeightProof 10 Data10.rule A 0 0 1 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_001
