module
public import Close10_222_0
public import Close10_222_1

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_222
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

noncomputable def table : Table := [Large10_222_0.block, Large10_222_1.block]

theorem count : width table = 78802 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 2 2 2) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_222_0.valid, Large10_222_1.valid, Bool.and_true]

theorem sorted : ordered 300 table = true := by decide +kernel

theorem bounded : ∀ b ∈ table, BlockBound 10 2 2 2 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Large10_222_0.bound_block
  · exact Large10_222_1.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 2 2 2 A).card ≤ 78802) :
    HeightProof 10 Data10.rule A 2 2 2 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_222
