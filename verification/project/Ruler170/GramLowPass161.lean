module

public import Ruler170.GramLowPass145
public import Ruler170.GramLowBank145

/-! Máscaras y diagonales desde el octeto 145 hasta el 160. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

noncomputable section
namespace Low

def prefix161 := appendWords 145 prefix145 bank145

theorem ok145 : Part chart prefix161 145 1 :=
  checked (by decide +kernel)

theorem ok146 : Part chart prefix161 146 1 :=
  checked (by decide +kernel)

theorem ok147 : Part chart prefix161 147 1 :=
  checked (by decide +kernel)

theorem ok148 : Part chart prefix161 148 1 :=
  checked (by decide +kernel)

theorem ok149 : Part chart prefix161 149 1 :=
  checked (by decide +kernel)

theorem ok150 : Part chart prefix161 150 1 :=
  checked (by decide +kernel)

theorem ok151 : Part chart prefix161 151 1 :=
  checked (by decide +kernel)

theorem ok152 : Part chart prefix161 152 1 :=
  checked (by decide +kernel)

theorem ok153 : Part chart prefix161 153 1 :=
  checked (by decide +kernel)

theorem ok154 : Part chart prefix161 154 1 :=
  checked (by decide +kernel)

theorem ok155 : Part chart prefix161 155 1 :=
  checked (by decide +kernel)

theorem ok156 : Part chart prefix161 156 1 :=
  checked (by decide +kernel)

theorem ok157 : Part chart prefix161 157 1 :=
  checked (by decide +kernel)

theorem ok158 : Part chart prefix161 158 1 :=
  checked (by decide +kernel)

theorem ok159 : Part chart prefix161 159 1 :=
  checked (by decide +kernel)

theorem ok160 : Part chart prefix161 160 1 :=
  checked (by decide +kernel)

theorem pass161 : Part chart prefix161 0 161 :=
  Part.chain (g := bank145) (n := 16) pass145
    (Part.join (s := 145) (m := 8) (n := 8) (Part.join (s := 145) (m := 4) (n := 4) (Part.join (s := 145) (m := 2) (n := 2) (Part.join (s := 145) (m := 1) (n := 1) ok145 ok146) (Part.join (s := 147) (m := 1) (n := 1) ok147 ok148)) (Part.join (s := 149) (m := 2) (n := 2) (Part.join (s := 149) (m := 1) (n := 1) ok149 ok150) (Part.join (s := 151) (m := 1) (n := 1) ok151 ok152))) (Part.join (s := 153) (m := 4) (n := 4) (Part.join (s := 153) (m := 2) (n := 2) (Part.join (s := 153) (m := 1) (n := 1) ok153 ok154) (Part.join (s := 155) (m := 1) (n := 1) ok155 ok156)) (Part.join (s := 157) (m := 2) (n := 2) (Part.join (s := 157) (m := 1) (n := 1) ok157 ok158) (Part.join (s := 159) (m := 1) (n := 1) ok159 ok160))))

end Low
end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.pass161
#print axioms Low.pass161
