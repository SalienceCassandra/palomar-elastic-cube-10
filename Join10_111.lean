module
public import RollingOrder
public import Close10_111_0
public import Close10_111_1
public import Close10_111_2

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_111
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def table : Table := [Large10_111_0.block, Large10_111_1.block, Large10_111_2.block]

theorem count : width table = 59563 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 1 1 1) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_111_0.valid, Large10_111_1.valid, Large10_111_2.valid, Bool.and_true]

private theorem bridge0 : separated Large10_111_0.block [Large10_111_1.block] = true := by decide +kernel
private theorem bridge1 : separated Large10_111_1.block [Large10_111_2.block] = true := by decide +kernel
theorem sorted : ordered 300 table = true :=
  orderedPair Large10_111_0.sorted bridge0 (orderedPair Large10_111_1.sorted bridge1 (Large10_111_2.sorted))

theorem bounded : ∀ b ∈ table, BlockBound 10 1 1 1 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact Large10_111_0.bound_block
  · exact Large10_111_1.bound_block
  · exact Large10_111_2.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 1 1 1 A).card ≤ 59563) :
    HeightProof 10 Data10.rule A 1 1 1 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_111
