module

public import Ruler170.LawTracks

/-! Entradas exactas. El pulso en el nudo inicial es cerrado, igual que la lectura en uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Ruler170.Jets
open Stationary Stationary.Solution
open Ruler170.GapNumeric (timesInt beginZ tipZ invZ)

def slope0 : ℝ := 5.282904404162
def firstP (n : ℤ) := n*5282904404162

def entryTrain (U V : Train) (s c : ℤ) :=
  ((timesInt (10^109) (Track.start U)).plus
   (timesInt (s*10^102) (Track.start V))).plus (Track.start [(knot,[-c*10^180])])

def frontO (n : ℤ) := entryTrain vEnd yEnd (-n) (beginZ n)
def frontI (n : ℤ) := entryTrain hEnd pEnd n (firstP n)

def backI (n : ℤ) := Track.start [(0,[(tipZ n-firstP n)*10^180])]
def backO (n : ℤ) :=
  (((Track.start [(0,[(tipZ n-beginZ n)*10^180])]).plus
    (timesInt (-tipZ n) (mulT hPos vPos))).plus
    (timesInt (invZ n) (mulT hPos yPos))).plus (timesInt (-invZ n) (mulT pPos vPos))

theorem sum_read (u v : Track) (x : ℝ) :
    Jets.read (u.plus v).seq x = Jets.read u.seq x + Jets.read v.seq x := read_add _ _ _

theorem times_read (a : ℤ) (u : Track) (x : ℝ) :
    Jets.read (timesInt a u).seq x = a*Jets.read u.seq x := read_scale _ _ _

theorem start_read (u : Train) (x : ℝ) :
    Jets.read (Track.start u).seq x = Jets.read u x := rfl

theorem entryTrain_eq (U V : Train) (s c : ℤ) (x : ℝ) :
    actual (entryTrain U V s c) x =
      evalT U Jets.S x + Gap.Curve.coeff s * evalT V Jets.S x - if b₀ ≤ x then (c:ℝ)/10^19 else 0 := by
  simp only [actual,entryTrain,sum_read,times_read,start_read,evalT,read_cons,read_nil,atom,knot_eq,
    Gap.Curve.coeff,Jets.S,E_eq,horner]
  split <;> push_cast <;> ring

def leftRef (β x : ℝ) :=
  evalT vEnd Jets.S x - β*evalT yEnd Jets.S x - if b₀ ≤ x then Gap.beginX β else 0

def rightRef (β x : ℝ) :=
  evalT hEnd Jets.S x + β*evalT pEnd Jets.S x - if b₀ ≤ x then β*slope0 else 0

theorem frontO_eq (n : ℤ) (x : ℝ) : actual (frontO n) x = leftRef (Gap.Curve.coeff n) x := by
  rw [frontO,entryTrain_eq,leftRef]
  simp only [Gap.Curve.coeff,beginZ,Gap.beginX]
  split <;> push_cast <;> ring

theorem frontI_eq (n : ℤ) (x : ℝ) : actual (frontI n) x = rightRef (Gap.Curve.coeff n) x := by
  rw [frontI,entryTrain_eq,rightRef]
  simp only [Gap.Curve.coeff,firstP,slope0]
  split <;> push_cast <;> ring

theorem backI_eq (n : ℤ) {x : ℝ} (p : 0 ≤ x) :
    actual (backI n) x = Gap.tip (Gap.Curve.coeff n) - Gap.Curve.coeff n * slope0 := by
  rw [actual,backI,start_read,constant_read _ p,Gap.tip,Gap.inverse,Gap.inverseSq,Gap.Curve.coeff,
    slope0,tipZ,firstP]
  push_cast
  ring

def extensionO (β x : ℝ) :=
  Gap.tip β * (1-Gap.approx false forward dual x) +
    β*Gap.inverse * (Gap.approx false forward yData x - Gap.approx false slope dual x)

theorem backO_eq (n : ℤ) {x : ℝ} (p : 0 ≤ x) :
    actual (backO n) x = extensionO (Gap.Curve.coeff n) x - Gap.beginX (Gap.Curve.coeff n) := by
  simp only [actual,backO,sum_read,times_read,start_read,constant_read _ p,extensionO,
    Gap.approx,Gap.operation,Jets.hPos_eq,Jets.pPos_eq,Jets.vPos_eq,Jets.yPos_eq,Jets.evalT]
  have J (u v : Train) : Jets.read (mulT u v).seq x = Jets.read (Jets.mix u v) x := rfl
  simp only [J,Jets.S,Gap.Curve.coeff,tipZ,invZ,beginZ,Gap.tip,Gap.inverse,Gap.inverseSq,Gap.beginX]
  push_cast
  ring

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.entryTrain_eq
#check @Law.frontO_eq
#check @Law.frontI_eq
#check @Law.backO_eq
#check @Law.backI_eq
#print axioms Law.entryTrain_eq
#print axioms Law.frontO_eq
#print axioms Law.frontI_eq
#print axioms Law.backO_eq
#print axioms Law.backI_eq
