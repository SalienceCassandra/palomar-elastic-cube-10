module
public import Chunks
/-! Reuse within-block order proofs, comparing just the two records at each boundary. -/
@[expose] public section
namespace Bulk

theorem orderedPair {m : Nat} {a b : Block} {bs : Table}
    (first : ordered m [a] = true) (bridge : separated a [b] = true)
    (tail : ordered m (b :: bs) = true) : ordered m (a :: b :: bs) = true := by
  obtain ⟨pos, len, distinct, _, _⟩ := ordered_cons.mp first
  exact ordered_cons.mpr ⟨pos, len, distinct, bridge, tail⟩

end Bulk
