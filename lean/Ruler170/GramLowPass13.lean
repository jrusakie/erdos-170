module

public import Ruler170.GramOctetChart
public import Ruler170.GramLowBank1

/-! Máscaras y diagonales desde el octeto 1 hasta el 12. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix13 := appendWords 1 prefix1 bank1

theorem ok1 : Part chart prefix13 1 1 :=
  checked (by decide +kernel)

theorem ok2 : Part chart prefix13 2 1 :=
  checked (by decide +kernel)

theorem ok3 : Part chart prefix13 3 1 :=
  checked (by decide +kernel)

theorem ok4 : Part chart prefix13 4 1 :=
  checked (by decide +kernel)

theorem ok5 : Part chart prefix13 5 1 :=
  checked (by decide +kernel)

theorem ok6 : Part chart prefix13 6 1 :=
  checked (by decide +kernel)

theorem ok7 : Part chart prefix13 7 1 :=
  checked (by decide +kernel)

theorem ok8 : Part chart prefix13 8 1 :=
  checked (by decide +kernel)

theorem ok9 : Part chart prefix13 9 1 :=
  checked (by decide +kernel)

theorem ok10 : Part chart prefix13 10 1 :=
  checked (by decide +kernel)

theorem ok11 : Part chart prefix13 11 1 :=
  checked (by decide +kernel)

theorem ok12 : Part chart prefix13 12 1 :=
  checked (by decide +kernel)

theorem pass13 : Part chart prefix13 0 13 :=
  Part.chain (g := bank1) (n := 12) pass1
    (Part.join (s := 1) (m := 6) (n := 6) (Part.join (s := 1) (m := 3) (n := 3) (Part.join (s := 1) (m := 1) (n := 2) ok1 (Part.join (s := 2) (m := 1) (n := 1) ok2 ok3)) (Part.join (s := 4) (m := 1) (n := 2) ok4 (Part.join (s := 5) (m := 1) (n := 1) ok5 ok6))) (Part.join (s := 7) (m := 3) (n := 3) (Part.join (s := 7) (m := 1) (n := 2) ok7 (Part.join (s := 8) (m := 1) (n := 1) ok8 ok9)) (Part.join (s := 10) (m := 1) (n := 2) ok10 (Part.join (s := 11) (m := 1) (n := 1) ok11 ok12))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass13
#print axioms Low.pass13
