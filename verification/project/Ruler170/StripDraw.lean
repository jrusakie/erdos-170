module

public import Ruler170.StripBoundary

/-! Suma finita exacta de términos de borde y reducción al polinomio de un extremo. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

open scoped ComplexConjugate

def edge (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | a::p => z*(a+edge z p)

theorem handle_conj (x : ℝ) : conj (handle x) = -handle x := by
  simp [handle,neg_div]

theorem draw_eq {p : List ℤ} {s x : ℝ} (h : parity p s) (u : 0 < x) :
    draw p x = phase x 1*edge (handle x) p + s*phase x (-1)*conj (edge (handle x) p) := by
  induction p generalizing s with
  | nil =>
    have H : E [] = fun _ ↦ 0 := rfl
    simp [draw,H,edge]
  | cons a p ih =>
    rw [draw_step h u,ih h.derivative,edge,map_mul,map_add,handle_conj,map_intCast,
      Complex.ofReal_neg]
    ring

theorem draw_bound {p : List ℤ} {s x : ℝ} (h : parity p s) (l : |s| = 1) (u : 0 < x) :
    ‖draw p x‖ ≤ 2*‖edge (handle x) p‖ := by
  rw [draw_eq h u]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,norm_eq_abs,
    phase_norm,phase_norm,l]
  exact le_of_eq (by ring)

theorem poly_bound {p : Panel} (s : p.Sound) {k : ℕ} {u : List ℤ}
    (h : ∀ t, eval u t = eval p.flip t*(1-t)^k) {x : ℝ} (b : 0 < x) :
    (p.d:ℝ)*‖osc p k x‖ ≤ 2*‖edge (handle x) (jet u)‖ := by
  have E (t : ℝ) : Jets.E (jet u) (1-t) = (p.d:ℝ)*(p.P t*t^k) := by
    have H := s.turn (1-t)
    rw [Panel.F,sub_sub_cancel] at H
    rw [jet_eval,h,sub_sub_cancel,← H]
    have K := s.dpos
    field_simp
  have A : parity (jet u) ((-1)^k) := by
    intro t
    rw [← sub_neg_eq_add,E,E,s.even,neg_eq_neg_one_mul t,mul_pow]
    ring
  have M : draw (jet u) x = (p.d:ℂ)*osc p k x := by
    rw [draw,osc,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [E,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring
  have H := draw_bound A (by simp) b
  rw [M,norm_mul,← Complex.ofReal_intCast,Complex.norm_real,norm_eq_abs,abs_of_pos s.dpos] at H
  exact H

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.draw_eq
#check @Ruler170.FinitePoly.Strip.draw_bound
#check @Ruler170.FinitePoly.Strip.poly_bound
#print axioms Ruler170.FinitePoly.Strip.draw_eq
#print axioms Ruler170.FinitePoly.Strip.draw_bound
#print axioms Ruler170.FinitePoly.Strip.poly_bound
