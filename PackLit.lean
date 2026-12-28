module
public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-! Read large base-16 constants by balanced concatenation. The output is
a natural number literal, with no additional declarations or assumptions. -/
public meta section
open Lean Elab Term

private def nibble (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87

private partial def parseHex (s : ByteArray) (l r : Nat) : Nat :=
  if r ≤ l+12 then Id.run do
    let mut a := 0
    for i in [l:r] do a := 16*a + nibble (Char.ofNat s[i]!.toNat)
    return a
  else
    let m := (l+r)/2
    (parseHex s l m <<< (4*(r-m))) ||| parseHex s m r

elab "hexNat% " x:str : term => do
  let s := x.getString
  unless s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throwError "invalid lowercase hex constant"
  return mkRawNatLit (parseHex s.toUTF8 0 s.utf8ByteSize)
