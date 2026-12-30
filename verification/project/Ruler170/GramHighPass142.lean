module

public import Ruler170.GramHighPass130
public import Ruler170.GramHighBank130

/-! Máscaras y diagonales desde el octeto 130 hasta el 141. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix142 := appendWords 130 prefix130 bank130

theorem ok130 : Part chart prefix142 130 1 :=
  checked (by decide +kernel)

theorem ok131 : Part chart prefix142 131 1 :=
  checked (by decide +kernel)

theorem ok132 : Part chart prefix142 132 1 :=
  checked (by decide +kernel)

theorem ok133 : Part chart prefix142 133 1 :=
  checked (by decide +kernel)

theorem ok134 : Part chart prefix142 134 1 :=
  checked (by decide +kernel)

theorem ok135 : Part chart prefix142 135 1 :=
  checked (by decide +kernel)

theorem ok136 : Part chart prefix142 136 1 :=
  checked (by decide +kernel)

theorem ok137 : Part chart prefix142 137 1 :=
  checked (by decide +kernel)

theorem ok138 : Part chart prefix142 138 1 :=
  checked (by decide +kernel)

theorem ok139 : Part chart prefix142 139 1 :=
  checked (by decide +kernel)

theorem ok140 : Part chart prefix142 140 1 :=
  checked (by decide +kernel)

theorem ok141 : Part chart prefix142 141 1 :=
  checked (by decide +kernel)

theorem pass142 : Part chart prefix142 0 142 :=
  Part.chain (g := bank130) (n := 12) pass130
    (Part.join (s := 130) (m := 6) (n := 6) (Part.join (s := 130) (m := 3) (n := 3) (Part.join (s := 130) (m := 1) (n := 2) ok130 (Part.join (s := 131) (m := 1) (n := 1) ok131 ok132)) (Part.join (s := 133) (m := 1) (n := 2) ok133 (Part.join (s := 134) (m := 1) (n := 1) ok134 ok135))) (Part.join (s := 136) (m := 3) (n := 3) (Part.join (s := 136) (m := 1) (n := 2) ok136 (Part.join (s := 137) (m := 1) (n := 1) ok137 ok138)) (Part.join (s := 139) (m := 1) (n := 2) ok139 (Part.join (s := 140) (m := 1) (n := 1) ok140 ok141))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass142
#print axioms High.pass142
