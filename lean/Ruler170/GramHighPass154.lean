module

public import Ruler170.GramHighPass142
public import Ruler170.GramHighBank142

/-! Máscaras y diagonales desde el octeto 142 hasta el 153. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix154 := appendWords 142 prefix142 bank142

theorem ok142 : Part chart prefix154 142 1 :=
  checked (by decide +kernel)

theorem ok143 : Part chart prefix154 143 1 :=
  checked (by decide +kernel)

theorem ok144 : Part chart prefix154 144 1 :=
  checked (by decide +kernel)

theorem ok145 : Part chart prefix154 145 1 :=
  checked (by decide +kernel)

theorem ok146 : Part chart prefix154 146 1 :=
  checked (by decide +kernel)

theorem ok147 : Part chart prefix154 147 1 :=
  checked (by decide +kernel)

theorem ok148 : Part chart prefix154 148 1 :=
  checked (by decide +kernel)

theorem ok149 : Part chart prefix154 149 1 :=
  checked (by decide +kernel)

theorem ok150 : Part chart prefix154 150 1 :=
  checked (by decide +kernel)

theorem ok151 : Part chart prefix154 151 1 :=
  checked (by decide +kernel)

theorem ok152 : Part chart prefix154 152 1 :=
  checked (by decide +kernel)

theorem ok153 : Part chart prefix154 153 1 :=
  checked (by decide +kernel)

theorem pass154 : Part chart prefix154 0 154 :=
  Part.chain (g := bank142) (n := 12) pass142
    (Part.join (s := 142) (m := 6) (n := 6) (Part.join (s := 142) (m := 3) (n := 3) (Part.join (s := 142) (m := 1) (n := 2) ok142 (Part.join (s := 143) (m := 1) (n := 1) ok143 ok144)) (Part.join (s := 145) (m := 1) (n := 2) ok145 (Part.join (s := 146) (m := 1) (n := 1) ok146 ok147))) (Part.join (s := 148) (m := 3) (n := 3) (Part.join (s := 148) (m := 1) (n := 2) ok148 (Part.join (s := 149) (m := 1) (n := 1) ok149 ok150)) (Part.join (s := 151) (m := 1) (n := 2) ok151 (Part.join (s := 152) (m := 1) (n := 1) ok152 ok153))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass154
#print axioms High.pass154
