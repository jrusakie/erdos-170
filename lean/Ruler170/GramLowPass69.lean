module

public import Ruler170.GramLowPass37
public import Ruler170.GramLowBank37

/-! Máscaras y diagonales desde el octeto 37 hasta el 68. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix69 := appendWords 37 prefix37 bank37

theorem ok37 : Part chart prefix69 37 1 :=
  checked (by decide +kernel)

theorem ok38 : Part chart prefix69 38 1 :=
  checked (by decide +kernel)

theorem ok39 : Part chart prefix69 39 1 :=
  checked (by decide +kernel)

theorem ok40 : Part chart prefix69 40 1 :=
  checked (by decide +kernel)

theorem ok41 : Part chart prefix69 41 1 :=
  checked (by decide +kernel)

theorem ok42 : Part chart prefix69 42 1 :=
  checked (by decide +kernel)

theorem ok43 : Part chart prefix69 43 1 :=
  checked (by decide +kernel)

theorem ok44 : Part chart prefix69 44 1 :=
  checked (by decide +kernel)

theorem ok45 : Part chart prefix69 45 1 :=
  checked (by decide +kernel)

theorem ok46 : Part chart prefix69 46 1 :=
  checked (by decide +kernel)

theorem ok47 : Part chart prefix69 47 1 :=
  checked (by decide +kernel)

theorem ok48 : Part chart prefix69 48 1 :=
  checked (by decide +kernel)

theorem ok49 : Part chart prefix69 49 1 :=
  checked (by decide +kernel)

theorem ok50 : Part chart prefix69 50 1 :=
  checked (by decide +kernel)

theorem ok51 : Part chart prefix69 51 1 :=
  checked (by decide +kernel)

theorem ok52 : Part chart prefix69 52 1 :=
  checked (by decide +kernel)

theorem ok53 : Part chart prefix69 53 1 :=
  checked (by decide +kernel)

theorem ok54 : Part chart prefix69 54 1 :=
  checked (by decide +kernel)

theorem ok55 : Part chart prefix69 55 1 :=
  checked (by decide +kernel)

theorem ok56 : Part chart prefix69 56 1 :=
  checked (by decide +kernel)

theorem ok57 : Part chart prefix69 57 1 :=
  checked (by decide +kernel)

theorem ok58 : Part chart prefix69 58 1 :=
  checked (by decide +kernel)

theorem ok59 : Part chart prefix69 59 1 :=
  checked (by decide +kernel)

theorem ok60 : Part chart prefix69 60 1 :=
  checked (by decide +kernel)

theorem ok61 : Part chart prefix69 61 1 :=
  checked (by decide +kernel)

theorem ok62 : Part chart prefix69 62 1 :=
  checked (by decide +kernel)

theorem ok63 : Part chart prefix69 63 1 :=
  checked (by decide +kernel)

theorem ok64 : Part chart prefix69 64 1 :=
  checked (by decide +kernel)

theorem ok65 : Part chart prefix69 65 1 :=
  checked (by decide +kernel)

theorem ok66 : Part chart prefix69 66 1 :=
  checked (by decide +kernel)

theorem ok67 : Part chart prefix69 67 1 :=
  checked (by decide +kernel)

theorem ok68 : Part chart prefix69 68 1 :=
  checked (by decide +kernel)

theorem pass69 : Part chart prefix69 0 69 :=
  Part.chain (g := bank37) (n := 32) pass37
    (Part.join (s := 37) (m := 16) (n := 16) (Part.join (s := 37) (m := 8) (n := 8) (Part.join (s := 37) (m := 4) (n := 4) (Part.join (s := 37) (m := 2) (n := 2) (Part.join (s := 37) (m := 1) (n := 1) ok37 ok38) (Part.join (s := 39) (m := 1) (n := 1) ok39 ok40)) (Part.join (s := 41) (m := 2) (n := 2) (Part.join (s := 41) (m := 1) (n := 1) ok41 ok42) (Part.join (s := 43) (m := 1) (n := 1) ok43 ok44))) (Part.join (s := 45) (m := 4) (n := 4) (Part.join (s := 45) (m := 2) (n := 2) (Part.join (s := 45) (m := 1) (n := 1) ok45 ok46) (Part.join (s := 47) (m := 1) (n := 1) ok47 ok48)) (Part.join (s := 49) (m := 2) (n := 2) (Part.join (s := 49) (m := 1) (n := 1) ok49 ok50) (Part.join (s := 51) (m := 1) (n := 1) ok51 ok52)))) (Part.join (s := 53) (m := 8) (n := 8) (Part.join (s := 53) (m := 4) (n := 4) (Part.join (s := 53) (m := 2) (n := 2) (Part.join (s := 53) (m := 1) (n := 1) ok53 ok54) (Part.join (s := 55) (m := 1) (n := 1) ok55 ok56)) (Part.join (s := 57) (m := 2) (n := 2) (Part.join (s := 57) (m := 1) (n := 1) ok57 ok58) (Part.join (s := 59) (m := 1) (n := 1) ok59 ok60))) (Part.join (s := 61) (m := 4) (n := 4) (Part.join (s := 61) (m := 2) (n := 2) (Part.join (s := 61) (m := 1) (n := 1) ok61 ok62) (Part.join (s := 63) (m := 1) (n := 1) ok63 ok64)) (Part.join (s := 65) (m := 2) (n := 2) (Part.join (s := 65) (m := 1) (n := 1) ok65 ok66) (Part.join (s := 67) (m := 1) (n := 1) ok67 ok68)))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass69
#print axioms Low.pass69
