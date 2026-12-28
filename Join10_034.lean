module
public import Close10_034_0

@[expose] public section
namespace Bulk.Large10_034
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false

def table : Table := [Large10_034_0.block]

theorem count : width table = 32598 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 0 3 4) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_034_0.valid, Bool.and_true]

theorem sorted : ordered 300 table = true := by decide +kernel

theorem bounded : ∀ b ∈ table, BlockBound 10 0 3 4 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact Large10_034_0.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 0 3 4 A).card ≤ 32598) :
    HeightProof 10 Data10.rule A 0 3 4 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_034
