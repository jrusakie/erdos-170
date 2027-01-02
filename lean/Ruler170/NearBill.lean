module

public import Ruler170.NearDual

/-! Del cuadrado medio en dos puntos al coste de una medida firmada sin densidad. -/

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


def quota (t s : ℝ) :=
  if t < 0.2 then 0.382 + 9.5 * |s| else 0.617 + 7 * |s|

def pay (t s : ℝ) := quota t s + 0.003

def debit (t : ℝ) (m : Factor) :=
  (∫ s, pay t s ∂m.pos) + ∫ s, pay t s ∂m.neg

def dir := Extra.axis (9/8) (-11/50)

theorem dir_ok : Signal dir :=
  Shares.plus (scaled _ chosen.one) (scaled _ chosen.two)

theorem quota_nn (t s : ℝ) : 0 ≤ quota t s := by
  unfold quota
  split <;> positivity

def MeanBound (b w t : ℝ) (f g : Test) (q : ℝ → ℝ) : Prop :=
  ∀ s, |s| ≤ 0.055 →
    Spectral.weight (image b w f g q s) + Spectral.weight (image b w f g q (-s)) ≤
      2 * quota t s ^ 2

variable {b w t : ℝ} {f g : Test} {q h : ℝ → ℝ}

theorem point_pair (a : Signal h) (d : Signal q) (e : Size (q-dir) 0.003)
    (m : MeanBound b w t f g q) {s : ℝ} (p : |s| ≤ 0.055) :
    |readPair b w f g dir h s| ≤ 2*√(Spectral.weight h)*pay t s := by
  have H := Forms.nonnegative h
  have v := m s p
  have A := Forms.schwarz a (image_ok b w f g d s)
  have B := Forms.schwarz a (image_ok b w f g d (-s))
  have C : |dot h (q-dir)| ≤ √(Spectral.weight h)*0.003 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt H]
    exact (Forms.schwarz a e.regular).trans (mul_le_mul_of_nonneg_left e.energy H)
  have Q := quota_nn t s
  have R : |readPair b w f g q h s| ≤ 2*√(Spectral.weight h)*quota t s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt H,readPair]
    linarith only [A,B,mul_le_mul_of_nonneg_left v H,
      sq_nonneg (dot h (image b w f g q s) - dot h (image b w f g q (-s)))]
  have E : readPair b w f g dir h s = readPair b w f g q h s + 2*dot h (q-dir) := by
    simp only [readPair,image,dot_sub a (screen_ok _ _ _ _) d,
      dot_sub a (screen_ok _ _ _ _) dir_ok,dot_sub a d dir_ok]
    ring
  rw [E,pay]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [C,R]

theorem read_cost (a : Signal h) (d : Signal q) (e : Size (q-dir) 0.003)
    (m : MeanBound b w t f g q) (hw : w ≤ 0.055)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (r : Shares.confined w μ) :
    |∫ s, readPair b w f g dir h s ∂μ| ≤ 2*√(Spectral.weight h) * ∫ s, pay t s ∂μ := by
  have c : Continuous (pay t) := by
    unfold pay quota
    by_cases v : t < 0.2 <;> simp only [v,ite_true,ite_false] <;> fun_prop
  have j : IntegrableOn (pay t) (Icc (-w) w) μ := c.integrableOn_Icc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem r] at j
  rw [← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (j.const_mul _) ?_
  filter_upwards [r] with z hz
  rw [Real.norm_eq_abs]
  exact point_pair a d e m ((abs_le.mpr ⟨hz.1,hz.2⟩).trans hw)

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.point_pair
#check @NearPrice.read_cost
#print axioms NearPrice.point_pair
#print axioms NearPrice.read_cost
