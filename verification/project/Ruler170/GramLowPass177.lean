module

public import Ruler170.GramLowPass161
public import Ruler170.GramLowBank161

/-! Máscaras y diagonales desde el octeto 161 hasta el 176. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix177 := appendWords 161 prefix161 bank161

theorem ok161 : Part chart prefix177 161 1 :=
  checked (by decide +kernel)

theorem ok162 : Part chart prefix177 162 1 :=
  checked (by decide +kernel)

theorem ok163 : Part chart prefix177 163 1 :=
  checked (by decide +kernel)

theorem ok164 : Part chart prefix177 164 1 :=
  checked (by decide +kernel)

theorem ok165 : Part chart prefix177 165 1 :=
  checked (by decide +kernel)

theorem ok166 : Part chart prefix177 166 1 :=
  checked (by decide +kernel)

theorem ok167 : Part chart prefix177 167 1 :=
  checked (by decide +kernel)

theorem ok168 : Part chart prefix177 168 1 :=
  checked (by decide +kernel)

theorem ok169 : Part chart prefix177 169 1 :=
  checked (by decide +kernel)

theorem ok170 : Part chart prefix177 170 1 :=
  checked (by decide +kernel)

theorem ok171 : Part chart prefix177 171 1 :=
  checked (by decide +kernel)

theorem ok172 : Part chart prefix177 172 1 :=
  checked (by decide +kernel)

theorem ok173 : Part chart prefix177 173 1 :=
  checked (by decide +kernel)

theorem ok174 : Part chart prefix177 174 1 :=
  checked (by decide +kernel)

theorem ok175 : Part chart prefix177 175 1 :=
  checked (by decide +kernel)

theorem ok176 : Part chart prefix177 176 1 :=
  checked (by decide +kernel)

theorem pass177 : Part chart prefix177 0 177 :=
  Part.chain (g := bank161) (n := 16) pass161
    (Part.join (s := 161) (m := 8) (n := 8) (Part.join (s := 161) (m := 4) (n := 4) (Part.join (s := 161) (m := 2) (n := 2) (Part.join (s := 161) (m := 1) (n := 1) ok161 ok162) (Part.join (s := 163) (m := 1) (n := 1) ok163 ok164)) (Part.join (s := 165) (m := 2) (n := 2) (Part.join (s := 165) (m := 1) (n := 1) ok165 ok166) (Part.join (s := 167) (m := 1) (n := 1) ok167 ok168))) (Part.join (s := 169) (m := 4) (n := 4) (Part.join (s := 169) (m := 2) (n := 2) (Part.join (s := 169) (m := 1) (n := 1) ok169 ok170) (Part.join (s := 171) (m := 1) (n := 1) ok171 ok172)) (Part.join (s := 173) (m := 2) (n := 2) (Part.join (s := 173) (m := 1) (n := 1) ok173 ok174) (Part.join (s := 175) (m := 1) (n := 1) ok175 ok176))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass177
#print axioms Low.pass177
