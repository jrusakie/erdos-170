module

public import Ruler170.GramLowPass133
public import Ruler170.GramLowBank133

/-! Máscaras y diagonales desde el octeto 133 hasta el 144. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix145 := appendWords 133 prefix133 bank133

theorem ok133 : Part chart prefix145 133 1 :=
  checked (by decide +kernel)

theorem ok134 : Part chart prefix145 134 1 :=
  checked (by decide +kernel)

theorem ok135 : Part chart prefix145 135 1 :=
  checked (by decide +kernel)

theorem ok136 : Part chart prefix145 136 1 :=
  checked (by decide +kernel)

theorem ok137 : Part chart prefix145 137 1 :=
  checked (by decide +kernel)

theorem ok138 : Part chart prefix145 138 1 :=
  checked (by decide +kernel)

theorem ok139 : Part chart prefix145 139 1 :=
  checked (by decide +kernel)

theorem ok140 : Part chart prefix145 140 1 :=
  checked (by decide +kernel)

theorem ok141 : Part chart prefix145 141 1 :=
  checked (by decide +kernel)

theorem ok142 : Part chart prefix145 142 1 :=
  checked (by decide +kernel)

theorem ok143 : Part chart prefix145 143 1 :=
  checked (by decide +kernel)

theorem ok144 : Part chart prefix145 144 1 :=
  checked (by decide +kernel)

theorem pass145 : Part chart prefix145 0 145 :=
  Part.chain (g := bank133) (n := 12) pass133
    (Part.join (s := 133) (m := 6) (n := 6) (Part.join (s := 133) (m := 3) (n := 3) (Part.join (s := 133) (m := 1) (n := 2) ok133 (Part.join (s := 134) (m := 1) (n := 1) ok134 ok135)) (Part.join (s := 136) (m := 1) (n := 2) ok136 (Part.join (s := 137) (m := 1) (n := 1) ok137 ok138))) (Part.join (s := 139) (m := 3) (n := 3) (Part.join (s := 139) (m := 1) (n := 2) ok139 (Part.join (s := 140) (m := 1) (n := 1) ok140 ok141)) (Part.join (s := 142) (m := 1) (n := 2) ok142 (Part.join (s := 143) (m := 1) (n := 1) ok143 ok144))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass145
#print axioms Low.pass145
