module

public import Ruler170.GramHighPass90
public import Ruler170.GramHighBank90

/-! Máscaras y diagonales desde el octeto 90 hasta el 109. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix110 := appendWords 90 prefix90 bank90

theorem ok90 : Part chart prefix110 90 1 :=
  checked (by decide +kernel)

theorem ok91 : Part chart prefix110 91 1 :=
  checked (by decide +kernel)

theorem ok92 : Part chart prefix110 92 1 :=
  checked (by decide +kernel)

theorem ok93 : Part chart prefix110 93 1 :=
  checked (by decide +kernel)

theorem ok94 : Part chart prefix110 94 1 :=
  checked (by decide +kernel)

theorem ok95 : Part chart prefix110 95 1 :=
  checked (by decide +kernel)

theorem ok96 : Part chart prefix110 96 1 :=
  checked (by decide +kernel)

theorem ok97 : Part chart prefix110 97 1 :=
  checked (by decide +kernel)

theorem ok98 : Part chart prefix110 98 1 :=
  checked (by decide +kernel)

theorem ok99 : Part chart prefix110 99 1 :=
  checked (by decide +kernel)

theorem ok100 : Part chart prefix110 100 1 :=
  checked (by decide +kernel)

theorem ok101 : Part chart prefix110 101 1 :=
  checked (by decide +kernel)

theorem ok102 : Part chart prefix110 102 1 :=
  checked (by decide +kernel)

theorem ok103 : Part chart prefix110 103 1 :=
  checked (by decide +kernel)

theorem ok104 : Part chart prefix110 104 1 :=
  checked (by decide +kernel)

theorem ok105 : Part chart prefix110 105 1 :=
  checked (by decide +kernel)

theorem ok106 : Part chart prefix110 106 1 :=
  checked (by decide +kernel)

theorem ok107 : Part chart prefix110 107 1 :=
  checked (by decide +kernel)

theorem ok108 : Part chart prefix110 108 1 :=
  checked (by decide +kernel)

theorem ok109 : Part chart prefix110 109 1 :=
  checked (by decide +kernel)

theorem pass110 : Part chart prefix110 0 110 :=
  Part.chain (g := bank90) (n := 20) pass90
    (Part.join (s := 90) (m := 10) (n := 10) (Part.join (s := 90) (m := 5) (n := 5) (Part.join (s := 90) (m := 2) (n := 3) (Part.join (s := 90) (m := 1) (n := 1) ok90 ok91) (Part.join (s := 92) (m := 1) (n := 2) ok92 (Part.join (s := 93) (m := 1) (n := 1) ok93 ok94))) (Part.join (s := 95) (m := 2) (n := 3) (Part.join (s := 95) (m := 1) (n := 1) ok95 ok96) (Part.join (s := 97) (m := 1) (n := 2) ok97 (Part.join (s := 98) (m := 1) (n := 1) ok98 ok99)))) (Part.join (s := 100) (m := 5) (n := 5) (Part.join (s := 100) (m := 2) (n := 3) (Part.join (s := 100) (m := 1) (n := 1) ok100 ok101) (Part.join (s := 102) (m := 1) (n := 2) ok102 (Part.join (s := 103) (m := 1) (n := 1) ok103 ok104))) (Part.join (s := 105) (m := 2) (n := 3) (Part.join (s := 105) (m := 1) (n := 1) ok105 ok106) (Part.join (s := 107) (m := 1) (n := 2) ok107 (Part.join (s := 108) (m := 1) (n := 1) ok108 ok109)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass110
#print axioms High.pass110
