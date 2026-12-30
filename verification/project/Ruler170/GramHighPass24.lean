module

public import Ruler170.GramOctetChart
public import Ruler170.GramHighBank0

/-! Máscaras y diagonales desde el octeto 0 hasta el 23. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace High

def prefix24 := appendWords 0 prefix0 bank0

theorem ok0 : Part chart prefix24 0 1 :=
  checked (by decide +kernel)

theorem ok1 : Part chart prefix24 1 1 :=
  checked (by decide +kernel)

theorem ok2 : Part chart prefix24 2 1 :=
  checked (by decide +kernel)

theorem ok3 : Part chart prefix24 3 1 :=
  checked (by decide +kernel)

theorem ok4 : Part chart prefix24 4 1 :=
  checked (by decide +kernel)

theorem ok5 : Part chart prefix24 5 1 :=
  checked (by decide +kernel)

theorem ok6 : Part chart prefix24 6 1 :=
  checked (by decide +kernel)

theorem ok7 : Part chart prefix24 7 1 :=
  checked (by decide +kernel)

theorem ok8 : Part chart prefix24 8 1 :=
  checked (by decide +kernel)

theorem ok9 : Part chart prefix24 9 1 :=
  checked (by decide +kernel)

theorem ok10 : Part chart prefix24 10 1 :=
  checked (by decide +kernel)

theorem ok11 : Part chart prefix24 11 1 :=
  checked (by decide +kernel)

theorem ok12 : Part chart prefix24 12 1 :=
  checked (by decide +kernel)

theorem ok13 : Part chart prefix24 13 1 :=
  checked (by decide +kernel)

theorem ok14 : Part chart prefix24 14 1 :=
  checked (by decide +kernel)

theorem ok15 : Part chart prefix24 15 1 :=
  checked (by decide +kernel)

theorem ok16 : Part chart prefix24 16 1 :=
  checked (by decide +kernel)

theorem ok17 : Part chart prefix24 17 1 :=
  checked (by decide +kernel)

theorem ok18 : Part chart prefix24 18 1 :=
  checked (by decide +kernel)

theorem ok19 : Part chart prefix24 19 1 :=
  checked (by decide +kernel)

theorem ok20 : Part chart prefix24 20 1 :=
  checked (by decide +kernel)

theorem ok21 : Part chart prefix24 21 1 :=
  checked (by decide +kernel)

theorem ok22 : Part chart prefix24 22 1 :=
  checked (by decide +kernel)

theorem ok23 : Part chart prefix24 23 1 :=
  checked (by decide +kernel)

theorem pass24 : Part chart prefix24 0 24 :=
  Part.chain (g := bank0) (n := 24) pass0
    (Part.join (s := 0) (m := 12) (n := 12) (Part.join (s := 0) (m := 6) (n := 6) (Part.join (s := 0) (m := 3) (n := 3) (Part.join (s := 0) (m := 1) (n := 2) ok0 (Part.join (s := 1) (m := 1) (n := 1) ok1 ok2)) (Part.join (s := 3) (m := 1) (n := 2) ok3 (Part.join (s := 4) (m := 1) (n := 1) ok4 ok5))) (Part.join (s := 6) (m := 3) (n := 3) (Part.join (s := 6) (m := 1) (n := 2) ok6 (Part.join (s := 7) (m := 1) (n := 1) ok7 ok8)) (Part.join (s := 9) (m := 1) (n := 2) ok9 (Part.join (s := 10) (m := 1) (n := 1) ok10 ok11)))) (Part.join (s := 12) (m := 6) (n := 6) (Part.join (s := 12) (m := 3) (n := 3) (Part.join (s := 12) (m := 1) (n := 2) ok12 (Part.join (s := 13) (m := 1) (n := 1) ok13 ok14)) (Part.join (s := 15) (m := 1) (n := 2) ok15 (Part.join (s := 16) (m := 1) (n := 1) ok16 ok17))) (Part.join (s := 18) (m := 3) (n := 3) (Part.join (s := 18) (m := 1) (n := 2) ok18 (Part.join (s := 19) (m := 1) (n := 1) ok19 ok20)) (Part.join (s := 21) (m := 1) (n := 2) ok21 (Part.join (s := 22) (m := 1) (n := 1) ok22 ok23)))))

end High
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @High.pass24
#print axioms High.pass24
