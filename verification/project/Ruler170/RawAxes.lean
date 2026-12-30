module

public import Ruler170.RawIntegral

/-! Las dos aproximaciones fijas de los ejes sólo necesitan una cota cuadrática. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def project (u v : ℝ → ℝ) (s y : ℝ) := s • u + y • v

structure Directions (u v : ℝ → ℝ) : Prop where
  left : Inside u
  right : Inside v
  one : Signal u
  two : Signal v
  err1 : Size (√dx • chosen.u-u) 0.00004
  err2 : Size (√dx • chosen.v-v) 0.00011

variable {u v f : ℝ → ℝ} {s y t : ℝ}

theorem Directions.ok (d : Directions u v) (s y : ℝ) : Signal (project u v s y) :=
  Shares.plus (scaled _ d.one) (scaled _ d.two)

theorem Directions.inside (d : Directions u v) (s y : ℝ) : Inside (project u v s y) := by
  intro x hx
  simp [project,d.left x hx,d.right x hx]

def fee (s y : ℝ) := dx * (s^2/2 + 5*y^2/4)
def spare (t : ℝ) := rawRadius t - 0.09*t

theorem spare_nn (p : t ∈ Icc (0:ℝ) b₀) : 0 ≤ spare t := by
  have B : b₀ ≤ 0.1602 := by norm_num [b₀]
  rw [spare,sub_nonneg,rawRadius,le_min_iff]
  constructor <;> linarith only [B,p.1,p.2]

theorem Directions.correct (d : Directions u v) (h : Signal f)
    (ht : t ∈ Icc (0:ℝ) b₀)
    (l : s ∈ Icc (0:ℝ) (230*t)) (r : y ∈ Icc (0:ℝ) (74*t))
    (p : 25 * Spectral.weight (f-project u v s y) + fee s y ≤ spare t ^ 2) :
    Shares.gap.cost chosen f ≤ rawRadius t ^ 2 := by
  let g := f-project u v s y
  let a := √(Spectral.weight g)
  have w : 0 ≤ Spectral.weight g := Forms.nonnegative _
  have x : a^2 = Spectral.weight g := sq_sqrt w
  have nn : 0 ≤ a := sqrt_nonneg _
  have j : Size g a := ⟨h.sub (d.ok _ _),nn,x.ge⟩
  have k := j.sub ((d.err1.scale l.1).add (d.err2.scale r.1))
  have C : Size (f-(√dx*s) • chosen.u-(√dx*y) • chosen.v) (a+0.018*t) := by
    refine Size.mono ?_ (show a+(s*0.00004+y*0.00011) ≤ a+0.018*t by
      linarith only [l.2,r.2,ht.1])
    convert k using 1
    ext z
    simp only [g,project,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have m : 0 ≤ fee s y := mul_nonneg dx_pos.le (by positivity)
  have b : 5*a ≤ spare t := by
    apply le_of_sq_le_sq _ (spare_nn ht)
    change 25*Spectral.weight g+fee s y ≤ _ at p
    nlinarith only [p,x,m]
  refine (Shares.gap.cost_trial chosen (by norm_num [Shares.gap]) (by norm_num [Shares.gap])
    h (√dx*s) (√dx*y)).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt dx_pos.le]
  have F : rawRadius t = spare t + 0.09*t := by unfold spare; ring
  change 25*Spectral.weight g + fee s y ≤ _ at p
  norm_num only [Shares.gap]
  rw [F]
  rw [fee] at p
  nlinarith only [p,x,C.energy,mul_le_mul_of_nonneg_right b ht.1]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Directions.ok
#check @RawPrice.Directions.inside
#check @RawPrice.Directions.correct
#print axioms RawPrice.Directions.ok
#print axioms RawPrice.Directions.inside
#print axioms RawPrice.Directions.correct
