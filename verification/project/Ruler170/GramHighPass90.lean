module

public import Ruler170.GramHighPass70
public import Ruler170.GramHighBank70

/-! Máscaras y diagonales desde el octeto 70 hasta el 89. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix90 := appendWords 70 prefix70 bank70

theorem ok70 : Part chart prefix90 70 1 :=
  checked (by decide +kernel)

theorem ok71 : Part chart prefix90 71 1 :=
  checked (by decide +kernel)

theorem ok72 : Part chart prefix90 72 1 :=
  checked (by decide +kernel)

theorem ok73 : Part chart prefix90 73 1 :=
  checked (by decide +kernel)

theorem ok74 : Part chart prefix90 74 1 :=
  checked (by decide +kernel)

theorem ok75 : Part chart prefix90 75 1 :=
  checked (by decide +kernel)

theorem ok76 : Part chart prefix90 76 1 :=
  checked (by decide +kernel)

theorem ok77 : Part chart prefix90 77 1 :=
  checked (by decide +kernel)

theorem ok78 : Part chart prefix90 78 1 :=
  checked (by decide +kernel)

theorem ok79 : Part chart prefix90 79 1 :=
  checked (by decide +kernel)

theorem ok80 : Part chart prefix90 80 1 :=
  checked (by decide +kernel)

theorem ok81 : Part chart prefix90 81 1 :=
  checked (by decide +kernel)

theorem ok82 : Part chart prefix90 82 1 :=
  checked (by decide +kernel)

theorem ok83 : Part chart prefix90 83 1 :=
  checked (by decide +kernel)

theorem ok84 : Part chart prefix90 84 1 :=
  checked (by decide +kernel)

theorem ok85 : Part chart prefix90 85 1 :=
  checked (by decide +kernel)

theorem ok86 : Part chart prefix90 86 1 :=
  checked (by decide +kernel)

theorem ok87 : Part chart prefix90 87 1 :=
  checked (by decide +kernel)

theorem ok88 : Part chart prefix90 88 1 :=
  checked (by decide +kernel)

theorem ok89 : Part chart prefix90 89 1 :=
  checked (by decide +kernel)

theorem pass90 : Part chart prefix90 0 90 :=
  Part.chain (g := bank70) (n := 20) pass70
    (Part.join (s := 70) (m := 10) (n := 10) (Part.join (s := 70) (m := 5) (n := 5) (Part.join (s := 70) (m := 2) (n := 3) (Part.join (s := 70) (m := 1) (n := 1) ok70 ok71) (Part.join (s := 72) (m := 1) (n := 2) ok72 (Part.join (s := 73) (m := 1) (n := 1) ok73 ok74))) (Part.join (s := 75) (m := 2) (n := 3) (Part.join (s := 75) (m := 1) (n := 1) ok75 ok76) (Part.join (s := 77) (m := 1) (n := 2) ok77 (Part.join (s := 78) (m := 1) (n := 1) ok78 ok79)))) (Part.join (s := 80) (m := 5) (n := 5) (Part.join (s := 80) (m := 2) (n := 3) (Part.join (s := 80) (m := 1) (n := 1) ok80 ok81) (Part.join (s := 82) (m := 1) (n := 2) ok82 (Part.join (s := 83) (m := 1) (n := 1) ok83 ok84))) (Part.join (s := 85) (m := 2) (n := 3) (Part.join (s := 85) (m := 1) (n := 1) ok85 ok86) (Part.join (s := 87) (m := 1) (n := 2) ok87 (Part.join (s := 88) (m := 1) (n := 1) ok88 ok89)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass90
#print axioms High.pass90
