module

public import Ruler170.GramHighPass48
public import Ruler170.GramHighBank48

/-! Máscaras y diagonales desde el octeto 48 hasta el 69. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix70 := appendWords 48 prefix48 bank48

theorem ok48 : Part chart prefix70 48 1 :=
  checked (by decide +kernel)

theorem ok49 : Part chart prefix70 49 1 :=
  checked (by decide +kernel)

theorem ok50 : Part chart prefix70 50 1 :=
  checked (by decide +kernel)

theorem ok51 : Part chart prefix70 51 1 :=
  checked (by decide +kernel)

theorem ok52 : Part chart prefix70 52 1 :=
  checked (by decide +kernel)

theorem ok53 : Part chart prefix70 53 1 :=
  checked (by decide +kernel)

theorem ok54 : Part chart prefix70 54 1 :=
  checked (by decide +kernel)

theorem ok55 : Part chart prefix70 55 1 :=
  checked (by decide +kernel)

theorem ok56 : Part chart prefix70 56 1 :=
  checked (by decide +kernel)

theorem ok57 : Part chart prefix70 57 1 :=
  checked (by decide +kernel)

theorem ok58 : Part chart prefix70 58 1 :=
  checked (by decide +kernel)

theorem ok59 : Part chart prefix70 59 1 :=
  checked (by decide +kernel)

theorem ok60 : Part chart prefix70 60 1 :=
  checked (by decide +kernel)

theorem ok61 : Part chart prefix70 61 1 :=
  checked (by decide +kernel)

theorem ok62 : Part chart prefix70 62 1 :=
  checked (by decide +kernel)

theorem ok63 : Part chart prefix70 63 1 :=
  checked (by decide +kernel)

theorem ok64 : Part chart prefix70 64 1 :=
  checked (by decide +kernel)

theorem ok65 : Part chart prefix70 65 1 :=
  checked (by decide +kernel)

theorem ok66 : Part chart prefix70 66 1 :=
  checked (by decide +kernel)

theorem ok67 : Part chart prefix70 67 1 :=
  checked (by decide +kernel)

theorem ok68 : Part chart prefix70 68 1 :=
  checked (by decide +kernel)

theorem ok69 : Part chart prefix70 69 1 :=
  checked (by decide +kernel)

theorem pass70 : Part chart prefix70 0 70 :=
  Part.chain (g := bank48) (n := 22) pass48
    (Part.join (s := 48) (m := 11) (n := 11) (Part.join (s := 48) (m := 5) (n := 6) (Part.join (s := 48) (m := 2) (n := 3) (Part.join (s := 48) (m := 1) (n := 1) ok48 ok49) (Part.join (s := 50) (m := 1) (n := 2) ok50 (Part.join (s := 51) (m := 1) (n := 1) ok51 ok52))) (Part.join (s := 53) (m := 3) (n := 3) (Part.join (s := 53) (m := 1) (n := 2) ok53 (Part.join (s := 54) (m := 1) (n := 1) ok54 ok55)) (Part.join (s := 56) (m := 1) (n := 2) ok56 (Part.join (s := 57) (m := 1) (n := 1) ok57 ok58)))) (Part.join (s := 59) (m := 5) (n := 6) (Part.join (s := 59) (m := 2) (n := 3) (Part.join (s := 59) (m := 1) (n := 1) ok59 ok60) (Part.join (s := 61) (m := 1) (n := 2) ok61 (Part.join (s := 62) (m := 1) (n := 1) ok62 ok63))) (Part.join (s := 64) (m := 3) (n := 3) (Part.join (s := 64) (m := 1) (n := 2) ok64 (Part.join (s := 65) (m := 1) (n := 1) ok65 ok66)) (Part.join (s := 67) (m := 1) (n := 2) ok67 (Part.join (s := 68) (m := 1) (n := 1) ok68 ok69)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass70
#print axioms High.pass70
