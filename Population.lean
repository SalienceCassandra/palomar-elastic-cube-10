module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Ring

/-!
# Counting set bits with parallel additions

At each stage every field of width k holds the population of its original
bits. Mask off alternate fields and add the two halves of every adjacent
pair in parallel. Two k-bit quantities always fit in a 2k-bit field, so no
carry can spill into the next pair. The number of stages is logarithmic in
the bit width. Only natural-number kernel operations are used at run time.
-/

@[expose] public section
namespace Bulk

/-- Retain the low k bits from each of n adjacent fields of width 2k. -/
def alternate (k n : Nat) : Nat :=
  ((1 <<< ((k+k)*n)) - 1) / ((1 <<< k) + 1)

/-- Each recursive call doubles the field width and halves the field count. -/
def popFields : Nat → Nat → Nat → Nat
  | 0, k, x => x &&& ((1 <<< k)-1)
  | l+1, k, x =>
    let m := alternate k (1 <<< l)
    popFields l (k+k) ((x &&& m) + ((x >>> k) &&& m))

/-- Population of the low 2^levels bits. Higher bits have no effect. -/
def pop (levels x : Nat) : Nat := popFields levels 1 x

private def stripes (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2^k - 1) + 2^(k+k) * stripes k n

private theorem stripes_mul (k n : Nat) :
    stripes k n * (2^k + 1) + 1 = 2^((k+k)*n) := by
  induction n with
  | zero => simp [stripes]
  | succ n ih =>
    rw [stripes, Nat.mul_succ (k+k) n, Nat.pow_add 2 ((k+k)*n), ← ih, Nat.pow_add 2 k k]
    let b := 2^k - 1
    have hb : 2^k = b+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    rw [hb, Nat.add_sub_cancel]
    ring

private theorem alternate_eq (k n : Nat) : alternate k n = stripes k n := by
  unfold alternate
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos _)
  rw [← stripes_mul, Nat.add_sub_cancel]

private theorem mask_succ (k n x : Nat) :
    (x &&& stripes k (n+1)) =
      x % 2^k + 2^(k+k) * (x / 2^(k+k) &&& stripes k n) := by
  have hl : 2^k - 1 < 2^(k+k) :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k k))
  rw [← Nat.mod_add_div (x &&& stripes k (n+1)) (2^(k+k)),
    Nat.and_mod_two_pow, Nat.and_div_two_pow, stripes,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k+k)), Nat.div_eq_of_lt hl,
    Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod]
  have hdiv : 2^k ∣ 2^(k+k) := ⟨2^k, Nat.pow_add _ _ _⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]

private def mergeFields (k n x : Nat) : Nat :=
  (x &&& stripes k n) + (x / 2^k &&& stripes k n)

private theorem mergeFields_succ (k n x : Nat) :
    mergeFields k (n+1) x =
      (x % 2^k + x / 2^k % 2^k) + 2^(k+k) * mergeFields k n (x / 2^(k+k)) := by
  unfold mergeFields
  rw [mask_succ, mask_succ, Nat.div_div_eq_div_mul x (2^k) (2^(k+k)),
    Nat.div_div_eq_div_mul x (2^(k+k)) (2^k), Nat.mul_comm (2^k) (2^(k+k))]
  ring

private def fieldSum (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2^k + fieldSum k n (x / 2^k)

private theorem merge_preserves (k n x : Nat) (hk : 0 < k) :
    fieldSum (k+k) n (mergeFields k n x) = fieldSum k (2*n) x := by
  induction n generalizing x with
  | zero => simp [fieldSum]
  | succ n ih =>
    have h1 := Nat.mod_lt x (Nat.two_pow_pos k)
    have h2 := Nat.mod_lt (x / 2^k) (Nat.two_pow_pos k)
    have h3 : 2 * 2^k ≤ 2^(k+k) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hk)
    have small : x % 2^k + x / 2^k % 2^k < 2^(k+k) := by omega
    rw [mergeFields_succ, fieldSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (k+k)), Nat.div_eq_of_lt small,
      Nat.zero_add, ih, Nat.mul_succ, fieldSum, fieldSum,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]

private theorem popFields_eq (l k x : Nat) (hk : 0 < k) :
    popFields l k x = fieldSum k (2^l) x := by
  induction l generalizing k x with
  | zero => simp [popFields, fieldSum, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  | succ l ih =>
    rw [popFields, Nat.one_shiftLeft, alternate_eq, Nat.shiftRight_eq_div_pow,
      ih _ _ (by omega), Nat.pow_succ', ← merge_preserves k (2^l) x hk]
    rfl

private theorem fieldSum_bits (n x : Nat) :
    fieldSum 1 n x = ∑ i ∈ Finset.range n, if x.testBit i = true then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [fieldSum]
  | succ n ih =>
    rw [fieldSum, Finset.sum_range_succ', Nat.add_comm, Nat.pow_one, ih]
    simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one x with he | he <;> simp [he]

theorem pop_all (levels x : Nat) :
    pop levels x = ((Finset.range (2^levels)).filter fun s => x.testBit s = true).card := by
  rw [pop, popFields_eq _ _ _ (by decide), fieldSum_bits, ← Finset.sum_filter]
  simp

theorem pop_correct (levels x : Nat) (_hx : x < 2^(2^levels)) :
    pop levels x = ((Finset.range (2^levels)).filter fun s => x.testBit s = true).card :=
  pop_all levels x

/-- Truncate the final, possibly short block before counting. -/
theorem pop_low_eq (levels w x : Nat) (hw : w ≤ 2^levels) :
    pop levels (x &&& ((1 <<< w)-1)) =
      ((Finset.range w).filter fun i => x.testBit i = true).card := by
  rw [pop_all, Nat.one_shiftLeft]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨lt_of_lt_of_le h.1 hw,h.2,h.1⟩⟩

end Bulk
