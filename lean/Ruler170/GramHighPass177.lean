module

public import Ruler170.GramHighPass166
public import Ruler170.GramHighBank166

/-! Máscaras y diagonales desde el octeto 166 hasta el 176. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix177 := appendWords 166 prefix166 bank166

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
  Part.chain (g := bank166) (n := 11) pass166
    (Part.join (s := 166) (m := 5) (n := 6) (Part.join (s := 166) (m := 2) (n := 3) (Part.join (s := 166) (m := 1) (n := 1) ok166 ok167) (Part.join (s := 168) (m := 1) (n := 2) ok168 (Part.join (s := 169) (m := 1) (n := 1) ok169 ok170))) (Part.join (s := 171) (m := 3) (n := 3) (Part.join (s := 171) (m := 1) (n := 2) ok171 (Part.join (s := 172) (m := 1) (n := 1) ok172 ok173)) (Part.join (s := 174) (m := 1) (n := 2) ok174 (Part.join (s := 175) (m := 1) (n := 1) ok175 ok176))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass177
#print axioms High.pass177
