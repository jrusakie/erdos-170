module

public import Ruler170.SmoothNarrow

/-! Radios para sumas y para restas con producto no negativo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

structure Size (f : ℝ → ℝ) (v : ℝ) : Prop where
  regular : Signal f
  positive : 0 ≤ v
  energy : Spectral.weight f ≤ v^2

namespace Size
variable {f g : ℝ → ℝ} {a d : ℝ}

theorem mono (u : Size f a) (l : a ≤ d) : Size f d :=
  ⟨u.regular,u.positive.trans l,u.energy.trans (pow_le_pow_left₀ u.positive l _)⟩

theorem add (u : Size f a) (v : Size g d) : Size (f+g) (a+d) := by
  have E := u.regular
  have J := v.regular
  have P := Shares.plus E J
  have R : dot g f ≤ d*a := by
    refine le_of_sq_le_sq ?_ (mul_nonneg v.positive u.positive)
    rw [mul_pow]
    exact (Forms.schwarz J E).trans
      (mul_le_mul v.energy u.energy (Forms.nonnegative _) (sq_nonneg _))
  refine ⟨P, add_nonneg u.positive v.positive,?_⟩
  rw [← square,dot_add P E J,Shares.symm _ f,Shares.symm _ g,dot_add E E J,dot_add J E J,
    square,square,Shares.symm f g]
  linarith only [u.energy,v.energy,R]

theorem sub (u : Size f a) (v : Size g d) : Size (f-g) (a+d) := by
  have V : Size ((-1:ℝ) • g) d := by
    refine ⟨scaled _ v.regular,v.positive,?_⟩
    rw [← square,dot_mul,mul_dot,square]
    linarith only [v.energy]
  simpa only [neg_one_smul,sub_eq_add_neg] using u.add V

theorem distance (u : Signal f) (v : Signal g)
    (n : ∀ x, 0 ≤ f x*g x) {c : ℝ} (p : 0 ≤ c)
    (e : Spectral.weight f + Spectral.weight g ≤ c^2) : Size (f-g) c := by
  have Z : 0 ≤ dot f g := integral_nonneg n
  have P := u.sub v
  refine ⟨P,p,?_⟩
  rw [← square,dot_sub P u v,Shares.symm _ f,Shares.symm _ g,dot_sub u u v,dot_sub v u v,
    square,square,Shares.symm g f]
  linarith only [e,Z]

end Size

theorem weight_mono (b : ℝ) {x y : ℝ} (l : x ≤ y) : Borel.weight b x ≤ Borel.weight b y :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [l])) (by norm_num)

def ledge (b w t c z : ℝ) :=
  wave b w (b-t) 0 c (stair z) - wave b w b 0 c (stair z)

theorem ledge_bound (b w : ℝ) {t c z : ℝ} (t0 : 0 ≤ t) (h : |c| ≤ 0.034)
    (e : |z| ≤ 0.055) : Size (ledge b w t c z) (2*0.0115*√|z|) := by
  have N := stair_narrow e
  have E (a : ℝ) (l : a ≤ b) : Size (wave b w a 0 c (stair z)) (0.0115*√|z|) := by
    refine ⟨N.wave_ok _ _ _ _ _,by positivity,(N.wave_bound _ _ _ _ _).trans ?_⟩
    have H := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at H
    have W := weight_mono b l
    rw [show Borel.weight b b = 0.055 by simp [Borel.weight]] at W
    have V := mul_le_mul H W (weight_pos _ _).le (sq_nonneg _)
    rw [stair_weight,mul_pow,Real.sq_sqrt (abs_nonneg _),zero_pow (by decide : 2 ≠ 0),zero_div]
    linarith only [mul_le_mul_of_nonneg_right V (abs_nonneg z),abs_nonneg z]
  exact ((E (b-t) (sub_le_self _ t0)).sub (E b le_rfl)).mono (by linarith)

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.Size.add
#check @Smooth.Size.distance
#check @Smooth.ledge_bound
#print axioms Smooth.Size.add
#print axioms Smooth.Size.distance
#print axioms Smooth.ledge_bound
