module

public import Ruler170.NearTables

/-! Comparación de las exponenciales con los tres polinomios de grado siete. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def halfDown : Vec := [635284036891255243775410176,-635284036587949754679296000,317642015585890153267200000,-105880657354366648320000000,26470112525746176000000000,-5293892973035520000000000,882084188160000000000000,-125716992000000000000000,15451200000000000000000,-1560000000000000000000,100000000000000000000]
def halfUp : Vec := [207280345104208215645618176,207280344800902726549504000,103640175108536087347200000,34546710528581959680000000,8636729444990976000000000,1727216356884480000000000,288100700160000000000000,40862208000000000000000,5371200000000000000000,440000000000000000000,100000000000000000000]
def fullDec : Vec := [362880000000000000000000000,-725760000000000000000000000,725760000000000000000000000,-483840000000000000000000000,241920000000000000000000000,-96768000000000000000000000,32256000000000000000000000,-9216000000000000000000000,2304000000000000000000000,-512000000000000000000000,102400000000000000000000]

def halfD : ℤ := 3628800 * 10^20
def mismatch (n : ℤ) (p q : Vec) :=
  Enclose.add (Enclose.mul n (product p p)) (Enclose.mul (-halfD^2) q)

theorem half_down (x : ℝ) :
    Enclose.eval halfDown x = halfD * Wide.approx (0.56-x) := by
  norm_num [halfDown,halfD,Enclose.eval,Wide.approx]
  ring

theorem half_up (x : ℝ) :
    Enclose.eval halfUp x = halfD * Wide.approx (x-0.56) := by
  norm_num [halfUp,halfD,Enclose.eval,Wide.approx]
  ring

theorem full_dec (x : ℝ) :
    Enclose.eval fullDec x = halfD * Wide.approx (-2*x) := by
  norm_num [fullDec,halfD,Enclose.eval,Wide.approx]
  ring

theorem match_bound {x t : ℝ} {p q : Vec} {n : ℤ} (h : x ∈ window)
    (e : Enclose.eval p x = halfD * Wide.approx t)
    (a : fixedCheck (10*10^43) (222*10^43) (mismatch n p q)
        (4000000*halfD^2) = true) :
    |(n:ℝ)/denom * Wide.approx t ^ 2 - ev q x| ≤ 0.000004 := by
  have H := fixedCheck.correct a (x := x) (by norm_num [site,RawPrice.twice,B]; constructor <;> linarith only [h.1,h.2])
  rw [mismatch,Enclose.eval_add,Enclose.eval_mul,Enclose.eval_mul,product_eval,e] at H
  norm_num [halfD,abs_le] at H
  norm_num [ev,denom,abs_le]
  constructor <;> linarith only [H.1,H.2]

theorem down_bound {x : ℝ} (h : x ∈ window) :
    |1.916700787 * Wide.approx (0.56-x)^2 - ev downRow x| ≤ 0.000004 := by
  have H := match_bound (n := 1916700787000) (q := downRow) h (half_down x) (by decide +kernel)
  norm_num [denom] at H ⊢
  exact H

theorem up_bound {x : ℝ} (h : x ∈ window) :
    |0.5217298426 * Wide.approx (x-0.56)^2 - ev upRow x| ≤ 0.000004 := by
  have H := match_bound (n := 521729842600) (q := upRow) h (half_up x) (by decide +kernel)
  norm_num [denom] at H ⊢
  exact H

theorem dec_bound {t : ℝ} (h : t ∈ Icc (0.105:ℝ) 0.355) :
    |exp (-2*t) - ev expRow t| ≤ 0.00000005 := by
  have a : fixedCheck (21*10^43) (71*10^43)
      (Enclose.add (Enclose.mul denom fullDec) (Enclose.mul (-halfD) expRow))
      (10000*halfD) = true := by decide +kernel
  have H := fixedCheck.correct a (x := t) (by norm_num [site,RawPrice.twice,B]; constructor <;> linarith only [h.1,h.2])
  rw [Enclose.eval_add,Enclose.eval_mul,Enclose.eval_mul,full_dec] at H
  norm_num [halfD,denom,abs_le] at H
  have E := abs_le.mp (exp_small (show |-2*t| ≤ 1 from
    abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩)).1
  norm_num [ev,denom,abs_le] at E ⊢
  constructor <;> linarith only [H.1,H.2,E.1,E.2]

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.down_bound
#check @NearPrice.up_bound
#check @NearPrice.dec_bound
#print axioms NearPrice.down_bound
#print axioms NearPrice.up_bound
#print axioms NearPrice.dec_bound
