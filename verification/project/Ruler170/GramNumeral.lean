module

public meta import Lean

/-!
Numerales de datos para las bandas y las tablas. La sintaxis sólo produce
un literal natural en el término elaborado. Las pruebas sobre ese literal
se reducen en el núcleo de manera independiente.
-/

public section
namespace Ruler170.Gram.Digits.Octets
open Lean Elab Term
meta section

/-- Grupos hexadecimales de menor a mayor peso, cada uno en orden usual. -/
private def expandHex (digits width pad : Nat) (s : String) : Option Nat := Id.run do
  if digits == 0 || 4*digits+pad > width || width > 576 then return none
  let mut acc := 0
  let mut chunk := 0
  let mut offset := 0
  let mut used := 0
  let mut part := 0
  let mut count := 0
  for c in s.toUTF8.data do
    let a := c.toNat
    if !(48 ≤ a && a ≤ 57 || 97 ≤ a && a ≤ 102) then return none
    let d := if a ≤ 57 then a-48 else a-87
    part := (part <<< 4) + d
    count := count + 1
    if count == digits then
      chunk := chunk + (part <<< (used+pad))
      used := used + width
      part := 0
      count := 0
      if 4608 ≤ used then
        acc := acc + (chunk <<< offset)
        offset := offset + used
        used := 0
        chunk := 0
  if count != 0 then return none
  return some (acc + (chunk <<< offset))

elab "gramDigits% " n:num w:num p:num s:str : term => do
  let some x := expandHex n.getNat w.getNat p.getNat s.getString
    | throwErrorAt s "Datos hexadecimales o anchura de cifra incompatibles"
  return mkRawNatLit x

end
end Ruler170.Gram.Digits.Octets
