module
public import RollingOrder
public import Close10_000_0
public import Close10_000_1
public import Close10_000_2
public import Close10_000_3
public import Close10_000_4
public import Close10_000_5
public import Close10_000_6
public import Close10_000_7
public import Close10_000_8
public import Close10_000_9
public import Close10_000_10
public import Close10_000_11
public import Close10_000_12
public import Close10_000_13
public import Close10_000_14
public import Close10_000_15
public import Close10_000_16

@[expose] public section
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
namespace Bulk.Large10_000
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option shiftLeft.threshold 1000000

noncomputable def table : Table := [Large10_000_0.block, Large10_000_1.block, Large10_000_2.block, Large10_000_3.block, Large10_000_4.block, Large10_000_5.block, Large10_000_6.block, Large10_000_7.block, Large10_000_8.block, Large10_000_9.block, Large10_000_10.block, Large10_000_11.block, Large10_000_12.block, Large10_000_13.block, Large10_000_14.block, Large10_000_15.block, Large10_000_16.block]

theorem count : width table = 132493 := by decide +kernel
theorem good : table.all (tripleOK Data10.rule 10 0 0 0) = true := by
  simp only [table, List.all_cons, List.all_nil, Large10_000_0.valid, Large10_000_1.valid, Large10_000_2.valid, Large10_000_3.valid, Large10_000_4.valid, Large10_000_5.valid, Large10_000_6.valid, Large10_000_7.valid, Large10_000_8.valid, Large10_000_9.valid, Large10_000_10.valid, Large10_000_11.valid, Large10_000_12.valid, Large10_000_13.valid, Large10_000_14.valid, Large10_000_15.valid, Large10_000_16.valid, Bool.and_true]

private theorem bridge0 : separated Large10_000_0.block [Large10_000_1.block] = true := by decide +kernel
private theorem bridge1 : separated Large10_000_1.block [Large10_000_2.block] = true := by decide +kernel
private theorem bridge2 : separated Large10_000_2.block [Large10_000_3.block] = true := by decide +kernel
private theorem bridge3 : separated Large10_000_3.block [Large10_000_4.block] = true := by decide +kernel
private theorem bridge4 : separated Large10_000_4.block [Large10_000_5.block] = true := by decide +kernel
private theorem bridge5 : separated Large10_000_5.block [Large10_000_6.block] = true := by decide +kernel
private theorem bridge6 : separated Large10_000_6.block [Large10_000_7.block] = true := by decide +kernel
private theorem bridge7 : separated Large10_000_7.block [Large10_000_8.block] = true := by decide +kernel
private theorem bridge8 : separated Large10_000_8.block [Large10_000_9.block] = true := by decide +kernel
private theorem bridge9 : separated Large10_000_9.block [Large10_000_10.block] = true := by decide +kernel
private theorem bridge10 : separated Large10_000_10.block [Large10_000_11.block] = true := by decide +kernel
private theorem bridge11 : separated Large10_000_11.block [Large10_000_12.block] = true := by decide +kernel
private theorem bridge12 : separated Large10_000_12.block [Large10_000_13.block] = true := by decide +kernel
private theorem bridge13 : separated Large10_000_13.block [Large10_000_14.block] = true := by decide +kernel
private theorem bridge14 : separated Large10_000_14.block [Large10_000_15.block] = true := by decide +kernel
private theorem bridge15 : separated Large10_000_15.block [Large10_000_16.block] = true := by decide +kernel
theorem sorted : ordered 300 table = true :=
  orderedPair Large10_000_0.sorted bridge0 (orderedPair Large10_000_1.sorted bridge1 (orderedPair Large10_000_2.sorted bridge2 (orderedPair Large10_000_3.sorted bridge3 (orderedPair Large10_000_4.sorted bridge4 (orderedPair Large10_000_5.sorted bridge5 (orderedPair Large10_000_6.sorted bridge6 (orderedPair Large10_000_7.sorted bridge7 (orderedPair Large10_000_8.sorted bridge8 (orderedPair Large10_000_9.sorted bridge9 (orderedPair Large10_000_10.sorted bridge10 (orderedPair Large10_000_11.sorted bridge11 (orderedPair Large10_000_12.sorted bridge12 (orderedPair Large10_000_13.sorted bridge13 (orderedPair Large10_000_14.sorted bridge14 (orderedPair Large10_000_15.sorted bridge15 (Large10_000_16.sorted))))))))))))))))

theorem bounded : ∀ b ∈ table, BlockBound 10 0 0 0 b := by
  intro b hb
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Large10_000_0.bound_block
  · exact Large10_000_1.bound_block
  · exact Large10_000_2.bound_block
  · exact Large10_000_3.bound_block
  · exact Large10_000_4.bound_block
  · exact Large10_000_5.bound_block
  · exact Large10_000_6.bound_block
  · exact Large10_000_7.bound_block
  · exact Large10_000_8.bound_block
  · exact Large10_000_9.bound_block
  · exact Large10_000_10.bound_block
  · exact Large10_000_11.bound_block
  · exact Large10_000_12.bound_block
  · exact Large10_000_13.bound_block
  · exact Large10_000_14.bound_block
  · exact Large10_000_15.bound_block
  · exact Large10_000_16.bound_block

theorem proved {A : Family}
    (num : (matchesAt 10 0 0 0 A).card ≤ 132493) :
    HeightProof 10 Data10.rule A 0 0 0 := by
  refine ⟨table,good,sorted,?_,bounded⟩
  rw [count]
  exact num

end Bulk.Large10_000
