module
public import Lean.Elab.Term
public meta import Lean.Elab.Term

/-! Parse rows of comma-separated pairs directly to `List (List (Nat × Nat))`.
Each emitted declaration contains only list, pair and numeral constructors. -/
public meta section
open Lean Elab Term

elab "pairRows% " x:str : term => do
  let α := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) α α
  let prod := mkApp2 (Lean.mkConst ``Prod.mk [.zero,.zero]) α α
  let row := mkApp (Lean.mkConst ``List [.zero]) pair
  let nil := Lean.mkConst ``List.nil [.zero]
  let cons := Lean.mkConst ``List.cons [.zero]
  let mut rows := mkApp nil row
  for line in (x.getString.splitOn ";").reverse do
    let mut entries := mkApp nil pair
    if !line.isEmpty then
      for entry in (line.splitOn " ").reverse do
        let [a,b] := entry.splitOn "," | throwError "expected two point IDs"
        let some p := a.toNat? | throwError "invalid endpoint"
        let some q := b.toNat? | throwError "invalid endpoint"
        let v := mkApp2 prod (mkRawNatLit p) (mkRawNatLit q)
        entries := mkApp3 cons pair v entries
    rows := mkApp3 cons row entries rows
  return rows
