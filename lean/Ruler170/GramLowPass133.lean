module

public import Ruler170.GramLowPass101
public import Ruler170.GramLowBank101

/-! Máscaras y diagonales desde el octeto 101 hasta el 132. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix133 := appendWords 101 prefix101 bank101

theorem ok101 : Part chart prefix133 101 1 :=
  checked (by decide +kernel)

theorem ok102 : Part chart prefix133 102 1 :=
  checked (by decide +kernel)

theorem ok103 : Part chart prefix133 103 1 :=
  checked (by decide +kernel)

theorem ok104 : Part chart prefix133 104 1 :=
  checked (by decide +kernel)

theorem ok105 : Part chart prefix133 105 1 :=
  checked (by decide +kernel)

theorem ok106 : Part chart prefix133 106 1 :=
  checked (by decide +kernel)

theorem ok107 : Part chart prefix133 107 1 :=
  checked (by decide +kernel)

theorem ok108 : Part chart prefix133 108 1 :=
  checked (by decide +kernel)

theorem ok109 : Part chart prefix133 109 1 :=
  checked (by decide +kernel)

theorem ok110 : Part chart prefix133 110 1 :=
  checked (by decide +kernel)

theorem ok111 : Part chart prefix133 111 1 :=
  checked (by decide +kernel)

theorem ok112 : Part chart prefix133 112 1 :=
  checked (by decide +kernel)

theorem ok113 : Part chart prefix133 113 1 :=
  checked (by decide +kernel)

theorem ok114 : Part chart prefix133 114 1 :=
  checked (by decide +kernel)

theorem ok115 : Part chart prefix133 115 1 :=
  checked (by decide +kernel)

theorem ok116 : Part chart prefix133 116 1 :=
  checked (by decide +kernel)

theorem ok117 : Part chart prefix133 117 1 :=
  checked (by decide +kernel)

theorem ok118 : Part chart prefix133 118 1 :=
  checked (by decide +kernel)

theorem ok119 : Part chart prefix133 119 1 :=
  checked (by decide +kernel)

theorem ok120 : Part chart prefix133 120 1 :=
  checked (by decide +kernel)

theorem ok121 : Part chart prefix133 121 1 :=
  checked (by decide +kernel)

theorem ok122 : Part chart prefix133 122 1 :=
  checked (by decide +kernel)

theorem ok123 : Part chart prefix133 123 1 :=
  checked (by decide +kernel)

theorem ok124 : Part chart prefix133 124 1 :=
  checked (by decide +kernel)

theorem ok125 : Part chart prefix133 125 1 :=
  checked (by decide +kernel)

theorem ok126 : Part chart prefix133 126 1 :=
  checked (by decide +kernel)

theorem ok127 : Part chart prefix133 127 1 :=
  checked (by decide +kernel)

theorem ok128 : Part chart prefix133 128 1 :=
  checked (by decide +kernel)

theorem ok129 : Part chart prefix133 129 1 :=
  checked (by decide +kernel)

theorem ok130 : Part chart prefix133 130 1 :=
  checked (by decide +kernel)

theorem ok131 : Part chart prefix133 131 1 :=
  checked (by decide +kernel)

theorem ok132 : Part chart prefix133 132 1 :=
  checked (by decide +kernel)

theorem pass133 : Part chart prefix133 0 133 :=
  Part.chain (g := bank101) (n := 32) pass101
    (Part.join (s := 101) (m := 16) (n := 16) (Part.join (s := 101) (m := 8) (n := 8) (Part.join (s := 101) (m := 4) (n := 4) (Part.join (s := 101) (m := 2) (n := 2) (Part.join (s := 101) (m := 1) (n := 1) ok101 ok102) (Part.join (s := 103) (m := 1) (n := 1) ok103 ok104)) (Part.join (s := 105) (m := 2) (n := 2) (Part.join (s := 105) (m := 1) (n := 1) ok105 ok106) (Part.join (s := 107) (m := 1) (n := 1) ok107 ok108))) (Part.join (s := 109) (m := 4) (n := 4) (Part.join (s := 109) (m := 2) (n := 2) (Part.join (s := 109) (m := 1) (n := 1) ok109 ok110) (Part.join (s := 111) (m := 1) (n := 1) ok111 ok112)) (Part.join (s := 113) (m := 2) (n := 2) (Part.join (s := 113) (m := 1) (n := 1) ok113 ok114) (Part.join (s := 115) (m := 1) (n := 1) ok115 ok116)))) (Part.join (s := 117) (m := 8) (n := 8) (Part.join (s := 117) (m := 4) (n := 4) (Part.join (s := 117) (m := 2) (n := 2) (Part.join (s := 117) (m := 1) (n := 1) ok117 ok118) (Part.join (s := 119) (m := 1) (n := 1) ok119 ok120)) (Part.join (s := 121) (m := 2) (n := 2) (Part.join (s := 121) (m := 1) (n := 1) ok121 ok122) (Part.join (s := 123) (m := 1) (n := 1) ok123 ok124))) (Part.join (s := 125) (m := 4) (n := 4) (Part.join (s := 125) (m := 2) (n := 2) (Part.join (s := 125) (m := 1) (n := 1) ok125 ok126) (Part.join (s := 127) (m := 1) (n := 1) ok127 ok128)) (Part.join (s := 129) (m := 2) (n := 2) (Part.join (s := 129) (m := 1) (n := 1) ok129 ok130) (Part.join (s := 131) (m := 1) (n := 1) ok131 ok132)))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass133
#print axioms Low.pass133
