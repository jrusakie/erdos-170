module

public import Ruler170.GramHighPass24
public import Ruler170.GramHighBank24

/-! Máscaras y diagonales desde el octeto 24 hasta el 47. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix48 := appendWords 24 prefix24 bank24

theorem ok24 : Part chart prefix48 24 1 :=
  checked (by decide +kernel)

theorem ok25 : Part chart prefix48 25 1 :=
  checked (by decide +kernel)

theorem ok26 : Part chart prefix48 26 1 :=
  checked (by decide +kernel)

theorem ok27 : Part chart prefix48 27 1 :=
  checked (by decide +kernel)

theorem ok28 : Part chart prefix48 28 1 :=
  checked (by decide +kernel)

theorem ok29 : Part chart prefix48 29 1 :=
  checked (by decide +kernel)

theorem ok30 : Part chart prefix48 30 1 :=
  checked (by decide +kernel)

theorem ok31 : Part chart prefix48 31 1 :=
  checked (by decide +kernel)

theorem ok32 : Part chart prefix48 32 1 :=
  checked (by decide +kernel)

theorem ok33 : Part chart prefix48 33 1 :=
  checked (by decide +kernel)

theorem ok34 : Part chart prefix48 34 1 :=
  checked (by decide +kernel)

theorem ok35 : Part chart prefix48 35 1 :=
  checked (by decide +kernel)

theorem ok36 : Part chart prefix48 36 1 :=
  checked (by decide +kernel)

theorem ok37 : Part chart prefix48 37 1 :=
  checked (by decide +kernel)

theorem ok38 : Part chart prefix48 38 1 :=
  checked (by decide +kernel)

theorem ok39 : Part chart prefix48 39 1 :=
  checked (by decide +kernel)

theorem ok40 : Part chart prefix48 40 1 :=
  checked (by decide +kernel)

theorem ok41 : Part chart prefix48 41 1 :=
  checked (by decide +kernel)

theorem ok42 : Part chart prefix48 42 1 :=
  checked (by decide +kernel)

theorem ok43 : Part chart prefix48 43 1 :=
  checked (by decide +kernel)

theorem ok44 : Part chart prefix48 44 1 :=
  checked (by decide +kernel)

theorem ok45 : Part chart prefix48 45 1 :=
  checked (by decide +kernel)

theorem ok46 : Part chart prefix48 46 1 :=
  checked (by decide +kernel)

theorem ok47 : Part chart prefix48 47 1 :=
  checked (by decide +kernel)

theorem pass48 : Part chart prefix48 0 48 :=
  Part.chain (g := bank24) (n := 24) pass24
    (Part.join (s := 24) (m := 12) (n := 12) (Part.join (s := 24) (m := 6) (n := 6) (Part.join (s := 24) (m := 3) (n := 3) (Part.join (s := 24) (m := 1) (n := 2) ok24 (Part.join (s := 25) (m := 1) (n := 1) ok25 ok26)) (Part.join (s := 27) (m := 1) (n := 2) ok27 (Part.join (s := 28) (m := 1) (n := 1) ok28 ok29))) (Part.join (s := 30) (m := 3) (n := 3) (Part.join (s := 30) (m := 1) (n := 2) ok30 (Part.join (s := 31) (m := 1) (n := 1) ok31 ok32)) (Part.join (s := 33) (m := 1) (n := 2) ok33 (Part.join (s := 34) (m := 1) (n := 1) ok34 ok35)))) (Part.join (s := 36) (m := 6) (n := 6) (Part.join (s := 36) (m := 3) (n := 3) (Part.join (s := 36) (m := 1) (n := 2) ok36 (Part.join (s := 37) (m := 1) (n := 1) ok37 ok38)) (Part.join (s := 39) (m := 1) (n := 2) ok39 (Part.join (s := 40) (m := 1) (n := 1) ok40 ok41))) (Part.join (s := 42) (m := 3) (n := 3) (Part.join (s := 42) (m := 1) (n := 2) ok42 (Part.join (s := 43) (m := 1) (n := 1) ok43 ok44)) (Part.join (s := 45) (m := 1) (n := 2) ok45 (Part.join (s := 46) (m := 1) (n := 1) ok46 ok47)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass48
#print axioms High.pass48
