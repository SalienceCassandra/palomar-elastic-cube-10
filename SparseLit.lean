module
public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-! Untrusted 24-bit field inputs for sides 10 and 11.

Both syntaxes read printable ASCII except double quote and backslash.
The first character contains the least significant field. For a weight
word, codes 1 to 63 are nonzero fields. Codes 64 to 84 represent 1 to
21 zero fields, and codes 85 to 92 represent 32 to 4096 zero fields
in powers of two. A site word carries six low bits per character.

The elaborator produces an ordinary natural number literal. Dual bounds
and mask equalities are proved separately in the kernel.
-/
public meta section

namespace Bulk.SparseLit
open Lean Elab Term

private def code (x : Nat) : Nat :=
  if x < 34 then x-32 else if x < 92 then x-33 else x-34

private def spread (v : Nat) : Nat :=
  (v &&& 1) ||| ((v &&& 2) <<< 23) ||| ((v &&& 4) <<< 46) |||
  ((v &&& 8) <<< 69) ||| ((v &&& 16) <<< 92) ||| ((v &&& 32) <<< 115)

private partial def expand (s : ByteArray) (mask : Bool) (l r : Nat) : Nat × Nat :=
  if r ≤ l+12 then Id.run do
    let mut x := 0
    let mut shift := 0
    for i in [l:r] do
      let v := code s[i]!.toNat
      if mask then
        x := x ||| (spread (v-1) <<< shift)
        shift := shift + 144
      else if v ≤ 63 then
        x := x ||| (v <<< shift)
        shift := shift + 24
      else
        let z := if v ≤ 84 then v-63 else 1 <<< (v-80)
        shift := shift + 24*z
    return (x, shift)
  else
    let m := (l+r)/2
    let (x,a) := expand s mask l m
    let (y,b) := expand s mask m r
    (x ||| (y <<< a), a+b)

private def numeral (s : String) (mask : Bool) : TermElabM Expr := do
  unless s.all (fun c => let v := c.toNat
      v ≥ 33 && v ≤ (if mask then 98 else 126) && v != 34 && v != 92) do
    throwError "invalid sparse literal"
  return mkRawNatLit (expand s.toUTF8 mask 0 s.utf8ByteSize).1

elab "weight63% " x:str : term => numeral x.getString false
elab "site6% " x:str : term => numeral x.getString true

end Bulk.SparseLit
