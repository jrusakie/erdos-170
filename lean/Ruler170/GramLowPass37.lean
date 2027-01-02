module

public import Ruler170.GramLowPass13
public import Ruler170.GramLowBank13

/-! Máscaras y diagonales desde el octeto 13 hasta el 36. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix37 := appendWords 13 prefix13 bank13

theorem ok13 : Part chart prefix37 13 1 :=
  checked (by decide +kernel)

theorem ok14 : Part chart prefix37 14 1 :=
  checked (by decide +kernel)

theorem ok15 : Part chart prefix37 15 1 :=
  checked (by decide +kernel)

theorem ok16 : Part chart prefix37 16 1 :=
  checked (by decide +kernel)

theorem ok17 : Part chart prefix37 17 1 :=
  checked (by decide +kernel)

theorem ok18 : Part chart prefix37 18 1 :=
  checked (by decide +kernel)

theorem ok19 : Part chart prefix37 19 1 :=
  checked (by decide +kernel)

theorem ok20 : Part chart prefix37 20 1 :=
  checked (by decide +kernel)

theorem ok21 : Part chart prefix37 21 1 :=
  checked (by decide +kernel)

theorem ok22 : Part chart prefix37 22 1 :=
  checked (by decide +kernel)

theorem ok23 : Part chart prefix37 23 1 :=
  checked (by decide +kernel)

theorem ok24 : Part chart prefix37 24 1 :=
  checked (by decide +kernel)

theorem ok25 : Part chart prefix37 25 1 :=
  checked (by decide +kernel)

theorem ok26 : Part chart prefix37 26 1 :=
  checked (by decide +kernel)

theorem ok27 : Part chart prefix37 27 1 :=
  checked (by decide +kernel)

theorem ok28 : Part chart prefix37 28 1 :=
  checked (by decide +kernel)

theorem ok29 : Part chart prefix37 29 1 :=
  checked (by decide +kernel)

theorem ok30 : Part chart prefix37 30 1 :=
  checked (by decide +kernel)

theorem ok31 : Part chart prefix37 31 1 :=
  checked (by decide +kernel)

theorem ok32 : Part chart prefix37 32 1 :=
  checked (by decide +kernel)

theorem ok33 : Part chart prefix37 33 1 :=
  checked (by decide +kernel)

theorem ok34 : Part chart prefix37 34 1 :=
  checked (by decide +kernel)

theorem ok35 : Part chart prefix37 35 1 :=
  checked (by decide +kernel)

theorem ok36 : Part chart prefix37 36 1 :=
  checked (by decide +kernel)

theorem pass37 : Part chart prefix37 0 37 :=
  Part.chain (g := bank13) (n := 24) pass13
    (Part.join (s := 13) (m := 12) (n := 12) (Part.join (s := 13) (m := 6) (n := 6) (Part.join (s := 13) (m := 3) (n := 3) (Part.join (s := 13) (m := 1) (n := 2) ok13 (Part.join (s := 14) (m := 1) (n := 1) ok14 ok15)) (Part.join (s := 16) (m := 1) (n := 2) ok16 (Part.join (s := 17) (m := 1) (n := 1) ok17 ok18))) (Part.join (s := 19) (m := 3) (n := 3) (Part.join (s := 19) (m := 1) (n := 2) ok19 (Part.join (s := 20) (m := 1) (n := 1) ok20 ok21)) (Part.join (s := 22) (m := 1) (n := 2) ok22 (Part.join (s := 23) (m := 1) (n := 1) ok23 ok24)))) (Part.join (s := 25) (m := 6) (n := 6) (Part.join (s := 25) (m := 3) (n := 3) (Part.join (s := 25) (m := 1) (n := 2) ok25 (Part.join (s := 26) (m := 1) (n := 1) ok26 ok27)) (Part.join (s := 28) (m := 1) (n := 2) ok28 (Part.join (s := 29) (m := 1) (n := 1) ok29 ok30))) (Part.join (s := 31) (m := 3) (n := 3) (Part.join (s := 31) (m := 1) (n := 2) ok31 (Part.join (s := 32) (m := 1) (n := 1) ok32 ok33)) (Part.join (s := 34) (m := 1) (n := 2) ok34 (Part.join (s := 35) (m := 1) (n := 1) ok35 ok36)))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass37
#print axioms Low.pass37
