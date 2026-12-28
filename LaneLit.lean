module
public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-! Compact notation for untrusted input literals. Each source bit or
hexadecimal digit is expanded into the low end of a 24-bit field. The
elaborator produces a numeral. All facts about its value are checked
after elaboration by the kernel. -/
public meta section
open Lean Elab Term

private def unpackDigit (q : Nat) (c : Char) : Nat :=
  let x := if c.isDigit then c.toNat - 48 else c.toNat - 87
  if q == 24 then x else
    (x &&& 1) ||| ((x &&& 2) <<< 23) ||| ((x &&& 4) <<< 46) ||| ((x &&& 8) <<< 69)

private partial def unpack (s : ByteArray) (q l r : Nat) : Nat :=
  if r ≤ l+8 then Id.run do
    let mut a := 0
    for i in [l:r] do
      a := (a <<< q) ||| unpackDigit q (Char.ofNat s[i]!.toNat)
    return a
  else
    let m := (l+r)/2
    (unpack s q l m <<< (q*(r-m))) ||| unpack s q m r

private def asWord (s : String) (q : Nat) : TermElabM Expr := do
  unless s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throwError "invalid hexadecimal word"
  return mkRawNatLit (unpack s.toUTF8 q 0 s.utf8ByteSize)

elab "lane1% " x:str : term => asWord x.getString 96
elab "lane4% " x:str : term => asWord x.getString 24
