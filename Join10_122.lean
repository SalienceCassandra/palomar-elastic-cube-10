module
public import Close10_122_0
public import Close10_122_1

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_122
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def table : Table := [Large10_122_0.block, Large10_122_1.block]

theorem count : width table = 55363 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 1 2 2) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_122_0.valid, Large10_122_1.valid, Bool.and_true]

theorem sorted : ordered 300 table = true := by decide +kernel

theorem bounded : ∀ b ∈ table, BlockBound 10 1 2 2 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Large10_122_0.bound_block
  · exact Large10_122_1.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 1 2 2 A).card ≤ 55363) :
    HeightProof 10 Data10.rule A 1 2 2 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_122
