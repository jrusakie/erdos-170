module

public import Ruler170.GramHighPass154
public import Ruler170.GramHighBank154

/-! Máscaras y diagonales desde el octeto 154 hasta el 165. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix166 := appendWords 154 prefix154 bank154

theorem ok154 : Part chart prefix166 154 1 :=
  checked (by decide +kernel)

theorem ok155 : Part chart prefix166 155 1 :=
  checked (by decide +kernel)

theorem ok156 : Part chart prefix166 156 1 :=
  checked (by decide +kernel)

theorem ok157 : Part chart prefix166 157 1 :=
  checked (by decide +kernel)

theorem ok158 : Part chart prefix166 158 1 :=
  checked (by decide +kernel)

theorem ok159 : Part chart prefix166 159 1 :=
  checked (by decide +kernel)

theorem ok160 : Part chart prefix166 160 1 :=
  checked (by decide +kernel)

theorem ok161 : Part chart prefix166 161 1 :=
  checked (by decide +kernel)

theorem ok162 : Part chart prefix166 162 1 :=
  checked (by decide +kernel)

theorem ok163 : Part chart prefix166 163 1 :=
  checked (by decide +kernel)

theorem ok164 : Part chart prefix166 164 1 :=
  checked (by decide +kernel)

theorem ok165 : Part chart prefix166 165 1 :=
  checked (by decide +kernel)

theorem pass166 : Part chart prefix166 0 166 :=
  Part.chain (g := bank154) (n := 12) pass154
    (Part.join (s := 154) (m := 6) (n := 6) (Part.join (s := 154) (m := 3) (n := 3) (Part.join (s := 154) (m := 1) (n := 2) ok154 (Part.join (s := 155) (m := 1) (n := 1) ok155 ok156)) (Part.join (s := 157) (m := 1) (n := 2) ok157 (Part.join (s := 158) (m := 1) (n := 1) ok158 ok159))) (Part.join (s := 160) (m := 3) (n := 3) (Part.join (s := 160) (m := 1) (n := 2) ok160 (Part.join (s := 161) (m := 1) (n := 1) ok161 ok162)) (Part.join (s := 163) (m := 1) (n := 2) ok163 (Part.join (s := 164) (m := 1) (n := 1) ok164 ok165))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass166
#print axioms High.pass166
