module

public import Ruler170.TreeFirstPrice

/-!
# Exact phase sums for the first child

The common scale 11·10^14 absorbs the secant denominator and the
decimal constants. The grid for the primary function is split at
the inner endpoint 1/10 of the left window.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.First
open Harmonic RootArc Phases

def topSum : Series :=
  [⟨-2278100000000000, 910643272211804580000000000, 521074190665511531600000000⟩,
   ⟨1960358400000000, 990791918021509120000000000, 568624488951798824960000000⟩,
   ⟨-76494000000000, 1531223873305968640000000000, 890001358360957419520000000⟩,
   ⟨873996200000000, 387309567953862656000000000, 216713214069068267520000000⟩]

def bottomSum : Series :=
  [⟨1035500000000000, 910643272211804580000000000, -65752554559609241600000000⟩,
   ⟨1035500000000000, 910643272211804580000000000, 65752554559609241600000000⟩,
   ⟨-1944800000000000, 990791918021509120000000000, 0⟩,
   ⟨-67100000000000, 1531223873305968640000000000, 0⟩,
   ⟨-4242700000000000, 387309567953862656000000000, 0⟩]

def topLeft : ℤ := -627987027012906
def topRight : ℤ := 472012972987094
def bottom : ℤ := -4720100000000000

theorem initial : grid topSum 100 topLeft 0 10 = true := by decide +kernel

noncomputable section

def primary (x : ℝ) : ℝ :=
  -0.141*(1.56027794204+1.5610178219) -
  2.071*cos (tone*(x-1/2)-0.73) -
  1.768*(2*(-0.504)*cos (11*(x-1/2)-0.813)) -
  0.061*(2*0.57*cos (17*(x-1/2)-1.381)) -
  3.857*(2*(-0.103)*cos (4.3*(x-1/2)-0.256))

def secondary (x : ℝ) : ℝ :=
  0.141 + 2.071*(10/11)*cos 0.73*cos (tone*x) -
  1.768*cos (11*x) - 0.061*cos (17*x) - 3.857*cos (4.3*x)

theorem top_eq (x : ℝ) :
    Phases.eval topSum x - (topRight:ℝ) = 1100000000000000*(primary x+0.011) := by
  norm_num [Phases.eval,topSum,Term.eval,R,primary,tone,freq,topRight]
  ring

theorem bottom_eq (x : ℝ) :
    Phases.eval bottomSum x - (bottom:ℝ) = 1100000000000000*(secondary x+4.15) := by
  have u : cos 0.73*cos (tone*x) = (cos (tone*x-0.73)+cos (tone*x+0.73))/2 := by
    rw [← two_mul_cos_mul_cos]
    ring
  unfold secondary
  rw [mul_assoc (2.071*(10/11)) (cos 0.73),u]
  norm_num [Phases.eval,bottomSum,Term.eval,R,tone,freq,bottom]
  ring

end
end Ruler170.Branches.Trees.First

open Ruler170.Branches.Trees.First
#check top_eq
#check bottom_eq
#print axioms top_eq
#print axioms bottom_eq
#print axioms initial
