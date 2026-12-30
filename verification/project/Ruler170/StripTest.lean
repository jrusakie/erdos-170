module

public import Ruler170.StripModel

/-! Montaje de las dos zonas y gasto de un error absoluto uniforme en el modelo. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def Approx (p : Panel) (D x L : ℝ) :=
  ∀ a ∈ Set.Icc (0:ℝ) 0.11, ∃ z : ℂ, ‖model p a x - z‖ ≤ 1e-9 ∧ gate D x * ‖z‖^2 ≤ L

theorem charge {u z : ℂ} {g e L : ℝ} (m : ‖u-z‖ ≤ e)
    (h : 0 ≤ g) (q : g ≤ 0.316) (c : g*‖z‖^2 ≤ L) :
    ‖u‖^2*g ≤ 1.01*L + 0.316*101*e^2 := by
  have H := norm_sub_norm_le u z
  have P := pow_le_pow_left₀ (norm_nonneg u) (show ‖u‖ ≤ ‖z‖+e by linarith only [H,m]) 2
  have S : ‖u‖^2 ≤ 1.01*‖z‖^2+101*e^2 := by
    linarith only [P,sq_nonneg (‖z‖-100*e)]
  linarith only [mul_le_mul_of_nonneg_right S h,c,mul_le_mul_of_nonneg_right q (sq_nonneg e)]

theorem tail_of_tests {p : Panel} {D Z L r v w m : ℝ} (d : 0 < D)
    (t : secondAbs p.clip ≤ m) (b : 0.556406*(1.01*L+0.316*101*(0.00025*m+1e-9)^2) ≤ 0.1*w)
    (h : 0 ≤ r) (s : r ≤ 0.055) (l : w ≤ v)
    (near : ∀ x ∈ Set.Icc D Z, Approx p D x L)
    (far : ∀ x, D ≤ x → Z ≤ x → Approx p D x L) : Tail p.single r D v := by
  intro x hx
  have A : Approx p D x L := (le_total x Z).elim
    (fun z ↦ near x ⟨hx.le,z⟩) (far x hx.le)
  have H : 2*r ∈ Set.Icc (0:ℝ) 0.11 := ⟨by linarith only [h],by linarith only [s]⟩
  obtain ⟨z,e,c⟩ := A _ H
  have K : ‖wave (tilted (2*r) p.clip) x-z‖ ≤ 0.00025*m+1e-9 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (model p (2*r) x) _).trans
      (add_le_add ((wave_model p H x).trans (mul_le_mul_of_nonneg_left t (by norm_num))) e)
  have W : wave (tilted (2*r) (fun _ ↦ 0)) x = 0 := by
    simp [Affine.Spill.Filtration.wave,tilted]
  simp only [Fin.sum_univ_two,Panel.single,ite_true,show (1:Fin 2) ≠ 0 by decide,
    ite_false,W,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  have M := charge K (gate_low d hx.le) (gate_high D x) c
  linarith only [M,b,l]

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.charge
#check @Ruler170.FinitePoly.Strip.tail_of_tests
#print axioms Ruler170.FinitePoly.Strip.charge
#print axioms Ruler170.FinitePoly.Strip.tail_of_tests
