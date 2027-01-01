module

public import Ruler170.StripOuter

/-! Cota conjunta de la cola para las tres amplitudes de Fourier. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

theorem tail_amplitude {p : Panel} {x a L : ℝ} (h : a ∈ Set.Icc (0:ℝ) 0.11)
    (u : 1.6116*‖osc p 0 x‖^2 ≤ 4*L) (v : 1.6116*‖osc p 1 x‖^2 ≤ 4*L)
    (w : 1.6116*‖osc p 2 x‖^2 ≤ 4*L) : 0.316*‖model p a x‖^2 ≤ L := by
  let M := √(4*L/1.6116)
  have H (k : ℕ) (e : 1.6116*‖osc p k x‖^2 ≤ 4*L) : ‖osc p k x‖ ≤ M :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ (by norm_num)).mpr (by linarith only [e]))
  have J := h.1
  have K : 0 ≤ L := by linarith only [u,sq_nonneg ‖osc p 0 x‖]
  have F : M^2 = 4*L/1.6116 := Real.sq_sqrt (by positivity)
  have E : ‖model p a x‖ ≤ 1.11605*M := by
    rw [model]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg J,
      Complex.norm_ofNat]
    have R : a^2/2 ≤ 0.00605 := by linarith only [pow_le_pow_left₀ J h.2 2]
    linarith only [H 0 u,mul_le_mul h.2 (H 1 v) (norm_nonneg _) (by norm_num),
      mul_le_mul R (H 2 w) (norm_nonneg _) (by norm_num)]
  have T := pow_le_pow_left₀ (norm_nonneg _) E 2
  rw [mul_pow,F] at T
  apply (mul_le_mul_of_nonneg_left T (by norm_num : (0:ℝ) ≤ 0.316)).trans
  rw [show 0.316*(1.11605^2*(4*L/1.6116)) = (0.316*1.11605^2*4/1.6116)*L by ring]
  exact mul_le_of_le_one_left K (by norm_num)

theorem remote {p : Panel} {x L D : ℝ}
    (u : 1.6116*‖osc p 0 x‖^2 ≤ 4*L) (v : 1.6116*‖osc p 1 x‖^2 ≤ 4*L)
    (w : 1.6116*‖osc p 2 x‖^2 ≤ 4*L) : Approx p D x L := by
  intro a ha
  exact ⟨model p a x, by norm_num,(mul_le_mul_of_nonneg_right (gate_high D x) (sq_nonneg _)).trans
    (tail_amplitude ha u v w)⟩

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.tail_amplitude
#check @Ruler170.FinitePoly.Strip.remote
#print axioms Ruler170.FinitePoly.Strip.tail_amplitude
#print axioms Ruler170.FinitePoly.Strip.remote
