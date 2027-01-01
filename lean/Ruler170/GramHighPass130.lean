module

public import Ruler170.GramHighPass110
public import Ruler170.GramHighBank110

/-! Máscaras y diagonales desde el octeto 110 hasta el 129. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix130 := appendWords 110 prefix110 bank110

theorem ok110 : Part chart prefix130 110 1 :=
  checked (by decide +kernel)

theorem ok111 : Part chart prefix130 111 1 :=
  checked (by decide +kernel)

theorem ok112 : Part chart prefix130 112 1 :=
  checked (by decide +kernel)

theorem ok113 : Part chart prefix130 113 1 :=
  checked (by decide +kernel)

theorem ok114 : Part chart prefix130 114 1 :=
  checked (by decide +kernel)

theorem ok115 : Part chart prefix130 115 1 :=
  checked (by decide +kernel)

theorem ok116 : Part chart prefix130 116 1 :=
  checked (by decide +kernel)

theorem ok117 : Part chart prefix130 117 1 :=
  checked (by decide +kernel)

theorem ok118 : Part chart prefix130 118 1 :=
  checked (by decide +kernel)

theorem ok119 : Part chart prefix130 119 1 :=
  checked (by decide +kernel)

theorem ok120 : Part chart prefix130 120 1 :=
  checked (by decide +kernel)

theorem ok121 : Part chart prefix130 121 1 :=
  checked (by decide +kernel)

theorem ok122 : Part chart prefix130 122 1 :=
  checked (by decide +kernel)

theorem ok123 : Part chart prefix130 123 1 :=
  checked (by decide +kernel)

theorem ok124 : Part chart prefix130 124 1 :=
  checked (by decide +kernel)

theorem ok125 : Part chart prefix130 125 1 :=
  checked (by decide +kernel)

theorem ok126 : Part chart prefix130 126 1 :=
  checked (by decide +kernel)

theorem ok127 : Part chart prefix130 127 1 :=
  checked (by decide +kernel)

theorem ok128 : Part chart prefix130 128 1 :=
  checked (by decide +kernel)

theorem ok129 : Part chart prefix130 129 1 :=
  checked (by decide +kernel)

theorem pass130 : Part chart prefix130 0 130 :=
  Part.chain (g := bank110) (n := 20) pass110
    (Part.join (s := 110) (m := 10) (n := 10) (Part.join (s := 110) (m := 5) (n := 5) (Part.join (s := 110) (m := 2) (n := 3) (Part.join (s := 110) (m := 1) (n := 1) ok110 ok111) (Part.join (s := 112) (m := 1) (n := 2) ok112 (Part.join (s := 113) (m := 1) (n := 1) ok113 ok114))) (Part.join (s := 115) (m := 2) (n := 3) (Part.join (s := 115) (m := 1) (n := 1) ok115 ok116) (Part.join (s := 117) (m := 1) (n := 2) ok117 (Part.join (s := 118) (m := 1) (n := 1) ok118 ok119)))) (Part.join (s := 120) (m := 5) (n := 5) (Part.join (s := 120) (m := 2) (n := 3) (Part.join (s := 120) (m := 1) (n := 1) ok120 ok121) (Part.join (s := 122) (m := 1) (n := 2) ok122 (Part.join (s := 123) (m := 1) (n := 1) ok123 ok124))) (Part.join (s := 125) (m := 2) (n := 3) (Part.join (s := 125) (m := 1) (n := 1) ok125 ok126) (Part.join (s := 127) (m := 1) (n := 2) ok127 (Part.join (s := 128) (m := 1) (n := 1) ok128 ok129)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass130
#print axioms High.pass130
