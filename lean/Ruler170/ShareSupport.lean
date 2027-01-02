module

public import Ruler170.ShareTilt
public import Ruler170.ShareData

/-!
# The two normalizations of the same filtered residual

The interval used in the cost has the actual profile width, possibly
zero. Enlarging it before evaluating the cost could weaken the bounds.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

variable {k : Tilt} (p : Profiles k) (s : Setting)

theorem unweighted (μ : Measure ℝ) (t : ℝ) :
    spread (tuned 2 μ) s.baseSignal t =
      √(Borel.weight s.b t) * spread μ s.D t := by
  rw [spread,tuned_apply,spread,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [Setting.baseSignal,root_shift,← mul_assoc,← mul_assoc,← exp_add]
  simp

theorem weighted (μ : Measure ℝ) (t : ℝ) :
    spread (tuned 4 μ) s.source t =
      Borel.weight s.b t * spread μ s.D t := by
  rw [spread,tuned_apply,spread,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [Setting.source,Borel.weight,Borel.weight,← mul_assoc,mul_left_comm (exp _),← exp_add]
  congr 3
  ring

variable {μ : Measure ℝ} {δ : ℝ}

def interval (s : Setting) (δ : ℝ) := Icc (s.b-δ) (1+δ)

theorem off (h : confined δ μ) {t : ℝ} (a : t ∉ interval s δ) : spread μ s.D t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with u hu
  apply s.piece.off
  exact fun H ↦ a ⟨by linarith only [H.1,hu.1],by linarith only [H.2,hu.2]⟩

namespace Profiles

theorem first (i : Fin 2) (t : ℝ) : s.components p.T i t =
    √(Borel.weight s.b t) * (p.N i).apply s.D t := by
  simp only [Setting.components,products,T,phased,Factor.apply,Pi.sub_apply,unweighted,mul_sub]

theorem second (i : Fin 2) (t : ℝ) : (p.P i).apply s.source t =
    √(Borel.weight s.b t) * s.components p.T i t := by
  rw [p.first,← mul_assoc,mul_self_sqrt (weight_pos _ _).le]
  simp only [P,phased,Factor.apply,Pi.sub_apply,weighted,mul_sub]

theorem vanish (i : Fin 2) {t : ℝ} (a : t ∉ interval s p.width) :
    (p.N i).apply s.D t = 0 := by
  rw [Factor.apply,Pi.sub_apply,off s (p.fits i).1 a,off s (p.fits i).2 a,sub_zero]

theorem confined_to (i : Fin 2) {t : ℝ} (a : t ∉ interval s p.width) :
    s.components p.T i t = 0 := by rw [p.first,p.vanish s i a,mul_zero]

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.second
