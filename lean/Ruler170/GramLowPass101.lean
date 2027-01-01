module

public import Ruler170.GramLowPass69
public import Ruler170.GramLowBank69

/-! Máscaras y diagonales desde el octeto 69 hasta el 100. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix101 := appendWords 69 prefix69 bank69

theorem ok69 : Part chart prefix101 69 1 :=
  checked (by decide +kernel)

theorem ok70 : Part chart prefix101 70 1 :=
  checked (by decide +kernel)

theorem ok71 : Part chart prefix101 71 1 :=
  checked (by decide +kernel)

theorem ok72 : Part chart prefix101 72 1 :=
  checked (by decide +kernel)

theorem ok73 : Part chart prefix101 73 1 :=
  checked (by decide +kernel)

theorem ok74 : Part chart prefix101 74 1 :=
  checked (by decide +kernel)

theorem ok75 : Part chart prefix101 75 1 :=
  checked (by decide +kernel)

theorem ok76 : Part chart prefix101 76 1 :=
  checked (by decide +kernel)

theorem ok77 : Part chart prefix101 77 1 :=
  checked (by decide +kernel)

theorem ok78 : Part chart prefix101 78 1 :=
  checked (by decide +kernel)

theorem ok79 : Part chart prefix101 79 1 :=
  checked (by decide +kernel)

theorem ok80 : Part chart prefix101 80 1 :=
  checked (by decide +kernel)

theorem ok81 : Part chart prefix101 81 1 :=
  checked (by decide +kernel)

theorem ok82 : Part chart prefix101 82 1 :=
  checked (by decide +kernel)

theorem ok83 : Part chart prefix101 83 1 :=
  checked (by decide +kernel)

theorem ok84 : Part chart prefix101 84 1 :=
  checked (by decide +kernel)

theorem ok85 : Part chart prefix101 85 1 :=
  checked (by decide +kernel)

theorem ok86 : Part chart prefix101 86 1 :=
  checked (by decide +kernel)

theorem ok87 : Part chart prefix101 87 1 :=
  checked (by decide +kernel)

theorem ok88 : Part chart prefix101 88 1 :=
  checked (by decide +kernel)

theorem ok89 : Part chart prefix101 89 1 :=
  checked (by decide +kernel)

theorem ok90 : Part chart prefix101 90 1 :=
  checked (by decide +kernel)

theorem ok91 : Part chart prefix101 91 1 :=
  checked (by decide +kernel)

theorem ok92 : Part chart prefix101 92 1 :=
  checked (by decide +kernel)

theorem ok93 : Part chart prefix101 93 1 :=
  checked (by decide +kernel)

theorem ok94 : Part chart prefix101 94 1 :=
  checked (by decide +kernel)

theorem ok95 : Part chart prefix101 95 1 :=
  checked (by decide +kernel)

theorem ok96 : Part chart prefix101 96 1 :=
  checked (by decide +kernel)

theorem ok97 : Part chart prefix101 97 1 :=
  checked (by decide +kernel)

theorem ok98 : Part chart prefix101 98 1 :=
  checked (by decide +kernel)

theorem ok99 : Part chart prefix101 99 1 :=
  checked (by decide +kernel)

theorem ok100 : Part chart prefix101 100 1 :=
  checked (by decide +kernel)

theorem pass101 : Part chart prefix101 0 101 :=
  Part.chain (g := bank69) (n := 32) pass69
    (Part.join (s := 69) (m := 16) (n := 16) (Part.join (s := 69) (m := 8) (n := 8) (Part.join (s := 69) (m := 4) (n := 4) (Part.join (s := 69) (m := 2) (n := 2) (Part.join (s := 69) (m := 1) (n := 1) ok69 ok70) (Part.join (s := 71) (m := 1) (n := 1) ok71 ok72)) (Part.join (s := 73) (m := 2) (n := 2) (Part.join (s := 73) (m := 1) (n := 1) ok73 ok74) (Part.join (s := 75) (m := 1) (n := 1) ok75 ok76))) (Part.join (s := 77) (m := 4) (n := 4) (Part.join (s := 77) (m := 2) (n := 2) (Part.join (s := 77) (m := 1) (n := 1) ok77 ok78) (Part.join (s := 79) (m := 1) (n := 1) ok79 ok80)) (Part.join (s := 81) (m := 2) (n := 2) (Part.join (s := 81) (m := 1) (n := 1) ok81 ok82) (Part.join (s := 83) (m := 1) (n := 1) ok83 ok84)))) (Part.join (s := 85) (m := 8) (n := 8) (Part.join (s := 85) (m := 4) (n := 4) (Part.join (s := 85) (m := 2) (n := 2) (Part.join (s := 85) (m := 1) (n := 1) ok85 ok86) (Part.join (s := 87) (m := 1) (n := 1) ok87 ok88)) (Part.join (s := 89) (m := 2) (n := 2) (Part.join (s := 89) (m := 1) (n := 1) ok89 ok90) (Part.join (s := 91) (m := 1) (n := 1) ok91 ok92))) (Part.join (s := 93) (m := 4) (n := 4) (Part.join (s := 93) (m := 2) (n := 2) (Part.join (s := 93) (m := 1) (n := 1) ok93 ok94) (Part.join (s := 95) (m := 1) (n := 1) ok95 ok96)) (Part.join (s := 97) (m := 2) (n := 2) (Part.join (s := 97) (m := 1) (n := 1) ok97 ok98) (Part.join (s := 99) (m := 1) (n := 1) ok99 ok100)))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass101
#print axioms Low.pass101
