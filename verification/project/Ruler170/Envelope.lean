module

public import Ruler170.ActualSpectrum
public import Ruler170.ClusterSplit

/-! # Two endpoint integrals suffice for the residual power bound -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Spectral

def ceiling (x : ℝ) := max (x^2) ((1/0.621922-x)^2)

theorem at_end {u : ℝ} (l : 0 ≤ u) (r : u ≤ 1/0.621922) (x : ℝ) :
    (u-x)^2 ≤ ceiling x := by
  rcases le_total u x with a|a
  · have v := pow_le_pow_left₀ (sub_nonneg.mpr a) (show x-u ≤ x by linarith only [l]) 2
    exact (by linarith only [v] : (u-x)^2 ≤ x^2).trans (le_max_left ..)
  exact (pow_le_pow_left₀ (sub_nonneg.mpr a) (sub_le_sub_right r x) 2).trans (le_max_right ..)

def blend (b : ℝ) := (b+0.004679)*1000000/10891

theorem interpolate {u b : ℝ} (hu : 0 ≤ u) (ku : u ≤ 1/0.621922)
    (l : -0.004679 ≤ b) (r : b ≤ 0.006212) (x y : ℝ) :
    (u-(x+b*y))^2 ≤
      (1-blend b)*ceiling (x+(-0.004679)*y) + blend b*ceiling (x+0.006212*y) := by
  have p : 0 ≤ blend b := by unfold blend; linarith only [l]
  have q : 0 ≤ 1-blend b := by unfold blend; linarith only [r]
  have X := mul_le_mul_of_nonneg_left (at_end hu ku (x+(-0.004679)*y)) q
  have Y := mul_le_mul_of_nonneg_left (at_end hu ku (x+0.006212*y)) p
  refine le_trans ?_ (add_le_add X Y)
  have E := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)) (sq_nonneg y)
  unfold blend
  linarith only [E]

def envelope (b : ℝ) (h p : ℝ → ℝ) (r t : ℝ) :=
  weight b t * ceiling (h t+r*p t)

def ResidualTests (b : ℝ) (h p : ℝ → ℝ) : Prop :=
  ∀ r ∈ ({-0.004679,0.006212} : Set ℝ), IntegrableOn (envelope b h p r) (Icc b 1) ∧
    (∫ t in Icc b 1, envelope b h p r t) ≤ 0.8827797

namespace Setting
variable (s : Setting)

def baseSignal (t : ℝ) := √(weight s.b t) * s.D t

theorem signal_piece : Stationary.Piece s.b s.baseSignal := by
  have m : Measurable (weight s.b) := by unfold weight; fun_prop
  obtain ⟨C,c⟩ := s.piece.bdd
  refine ⟨m.sqrt.mul s.piece.meas,⟨√(weight s.b 1)*C,fun t ↦ ?_⟩,
    fun t ht ↦ by rw [baseSignal,s.piece.off t ht,mul_zero]⟩
  rw [baseSignal,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  by_cases z : t ∈ Icc s.b 1
  · exact mul_le_mul (sqrt_le_sqrt (weight_mono s.b z.2)) (c t) (abs_nonneg _) (sqrt_nonneg _)
  rw [s.piece.off t z,abs_zero,mul_zero]
  exact mul_nonneg (sqrt_nonneg _) ((abs_nonneg _).trans (c 0))

theorem signal_regular : Regular s.baseSignal := by
  have p := s.signal_piece
  exact ⟨p.integrable,by simpa only [pow_two] using p.pair_int p.integrable⟩

theorem signal_energy (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    (e : ResidualTests s.b s.h s.p) : Spectral.weight s.baseSignal ≤ 0.8827797 := by
  obtain ⟨i,X⟩ := e (-0.004679) (by simp)
  obtain ⟨j,Y⟩ := e 0.006212 (by simp)
  have p : -0.004679 ≤ s.β := by
    unfold β Split.shift
    linarith only [d.diff_lo,d.gap_lo]
  have q := (abs_le.mp (s.shift_cap d l)).2
  have A : 0 ≤ blend s.β := by unfold blend; linarith only [p]
  have B : 0 ≤ 1-blend s.β := by unfold blend; linarith only [q]
  rw [Spectral.weight,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc s.b 1)
    (fun t ht ↦ by rw [s.signal_piece.off t ht]; norm_num)]
  refine le_trans (integral_mono s.signal_regular.second.integrableOn
    ((i.const_mul (1-blend s.β)).add (j.const_mul (blend s.β))) ?_) ?_
  · intro t
    obtain ⟨v,w⟩ := Split.limits s.small s.b t
    have H := w.trans (one_div_le_one_div_of_le (by norm_num) d.low)
    change (s.baseSignal t)^2 ≤ (1-blend s.β)*envelope s.b s.h s.p (-0.004679) t +
      blend s.β*envelope s.b s.h s.p 0.006212 t
    rw [baseSignal,mul_pow,sq_sqrt (weight_pos _ _).le]
    have K := mul_le_mul_of_nonneg_left (interpolate v H p q (s.h t) (s.p t)) (weight_pos s.b t).le
    change weight s.b t * (Split.density s.μ s.b t - (s.h t + s.β*s.p t))^2 ≤ _
    unfold envelope
    linarith only [K]
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left X B,mul_le_mul_of_nonneg_left Y A]

end Setting
end Ruler170.Borel
#print axioms Ruler170.Borel.Setting.signal_energy
