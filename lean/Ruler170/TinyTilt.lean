module

public import Ruler170.TinySlab

/-! Cancelación del término constante y el lineal antes del corte. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def rate (L : ℝ) := 0.11/L
def trial (L x : ℝ) := f x + rate L*(x*f x)
def coverAbs (L x : ℝ) := |f x| + rate L*(|f x| * |x|)
def major (L x : ℝ) := 0.52 * rate L^2 * (|f x| * x^2) + (coverAbs L x - slice L (coverAbs L) x)

theorem tilted_int {g : ℝ → ℝ} (j : Continuous g) (a L : ℝ) :
    Integrable (tilted a (slice L g)) := by
  have E : tilted a (slice L g) = slice L (fun x ↦ exp (a*x)*g x) := by
    funext x
    rw [tilted,slice,slice,indicator_mul_right]
  rw [E]
  exact (Shares.restricted (by fun_prop)).first

theorem wave_gap {g u G : ℝ → ℝ} (j : Integrable g) (k : Integrable u) (l : Integrable G)
    (a : ∀ x, |g x-u x| ≤ G x) (t : ℝ) :
    ‖Filtration.wave g t-Filtration.wave u t‖ ≤ ∫ x, G x := by
  rw [Filtration.wave,Filtration.wave,← integral_sub (wave_int j t) (wave_int k t)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((wave_int j t).sub (wave_int k t)).norm l
  intro x
  change ‖phase t x * (g x:ℂ)-phase t x * (u x:ℂ)‖ ≤ G x
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,phase_norm,one_mul,Complex.norm_real,norm_eq_abs]
  exact a x

theorem trial_int (L : ℝ) : Integrable (trial L) :=
  f_int.add (xf_int.const_mul (rate L))

theorem trial_zero (L : ℝ) {t : ℝ} (h : 1 < t) : Filtration.wave (trial L) t = 0 := by
  have E (x : ℝ) : phase t x * (trial L x:ℂ) =
      phase t x*(f x:ℂ) + (rate L:ℂ)*(phase t x*((x*f x:ℝ):ℂ)) := by
    unfold trial
    push_cast
    ring
  rw [Filtration.wave]
  simp_rw [E]
  rw [integral_add (wave_int f_int t) ((wave_int xf_int t).const_mul _),integral_const_mul]
  change Filtration.wave f t + (rate L:ℂ)*Filtration.wave (fun x ↦ x*f x) t = 0
  rw [cancel_f h,cancel_xf h,mul_zero,add_zero]

theorem coverAbs_int (L : ℝ) : Integrable (coverAbs L) :=
  f_int.abs.add (first_int.const_mul _)

theorem major_int (L : ℝ) : Integrable (major L) :=
  (second_int.const_mul _).add ((coverAbs_int L).sub ((coverAbs_int L).indicator measurableSet_Icc))

theorem coverAbs_even (L x : ℝ) : coverAbs L (-x) = coverAbs L x := by
  rw [coverAbs,f_even,abs_neg,coverAbs]

theorem exp_error {x : ℝ} (h : |x| ≤ 0.11) :
    |exp x - 1 - x| ≤ 0.52*x^2 := by
  obtain ⟨A,B⟩ := abs_le.mp (exp_quad h)
  unfold Strip.quad at A B
  rw [abs_le]
  constructor <;> linarith only [A,B,sq_nonneg x]

theorem rate_pos {L : ℝ} (h : 0 < L) : 0 < rate L := by unfold rate;positivity

theorem on_cut {L x : ℝ} (p : 0 < L) (i : x ∈ Icc (-L) L) : |rate L*x| ≤ 0.11 := by
  rw [abs_mul,abs_of_pos (rate_pos p)]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr i) (rate_pos p).le).trans_eq
    (div_mul_cancel₀ _ p.ne')

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.wave_gap
#check @Ruler170.FinitePoly.Tiny.trial_zero
#check @Ruler170.FinitePoly.Tiny.exp_error
#print axioms Ruler170.FinitePoly.Tiny.wave_gap
#print axioms Ruler170.FinitePoly.Tiny.trial_zero
#print axioms Ruler170.FinitePoly.Tiny.exp_error
