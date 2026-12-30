module

public import Ruler170.ReserveVariation

/-! La extensión por cero de la variación tiene coste de traslación a lo sumo 24. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Stationary.Solution

def inc (f : ℝ → ℝ) (z : ℝ) (x : ℝ) := f (x+z) - f x

theorem inc_piece {g : ℝ → ℝ} {a z : ℝ} (G : Piece a g) (p : 0 ≤ z) :
    Piece (a-z) (inc g z) :=
  (Shift.displaced G p).sub (G.extend (sub_le_self _ p))

theorem inc_corr {g f : ℝ → ℝ} {a b z : ℝ} (F : Piece a f) (G : Piece b g)
    (x : ℝ) : Stationary.corr f (inc g z) x =
      Stationary.corr f g (x+z) - Stationary.corr f g x := by
  rw [Stationary.corr,Stationary.corr,Stationary.corr,
    ← integral_sub (F.product G.integrable _) (F.product G.integrable _)]
  simp only [inc,mul_sub,add_assoc]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem p_area : Stationary.size u.p ≤ 2.62 := by
  obtain ⟨_,S⟩ := d.stationary
  exact verified_residuals.narrow.toTables.variation_size S.1 d.variation

theorem h_shift {z : ℝ} (p : 0 ≤ z) : Stationary.size (inc u.h z) ≤ 3.2*z := by
  obtain ⟨_,S⟩ := d.stationary
  unfold inc
  simpa only [add_zero,sub_zero] using S.shift_size p

theorem p_point {z : ℝ} (p : 0 ≤ z) (x : ℝ) :
    u.a * |inc u.p z x| ≤ |inc u.h z x| +
      rightDiff u.b z (Stationary.corr u.p (inc u.h z)) x + u.a * strip (u.b-z) u.b 5.284 x := by
  obtain ⟨_,S⟩ := d.stationary
  have n := S.1.atom_pos.le
  rw [rightDiff]
  split
  · next e =>
    have H := AtZero.extended d x e
    have L := AtZero.extended d (x+z) (e.trans (le_add_of_nonneg_right p))
    have R : u.a * inc u.p z x = -inc u.h z x - Stationary.corr u.p (inc u.h z) x +
        Stationary.corr u.p (inc u.h z) (-x-z) := by
      rw [inc_corr u.slope u.primal,inc_corr u.slope u.primal,sub_add_cancel,
        show -x-z = -(x+z) by ring,← u.primal.corr_flip u.slope,← u.primal.corr_flip u.slope]
      unfold inc
      linarith only [H,L]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg n (strip_pos (by norm_num) _))
    rw [← abs_of_nonneg n,← abs_mul,R]
    refine (abs_add_le _ _).trans ?_
    have Q := abs_sub (-(inc u.h z x)) (Stationary.corr u.p (inc u.h z) x)
    rw [abs_neg] at Q
    linarith only [Q]
  · next e =>
    have l : |inc u.p z x| ≤ strip (u.b-z) u.b 5.284 x := by
      rw [inc,u.slope.off x (fun H ↦ e H.1),sub_zero]
      rcases le_or_gt u.b (x+z) with i|i
      · rw [strip,indicator_of_mem (show x ∈ Icc (u.b-z) u.b from
          ⟨by linarith only [i],(lt_of_not_ge e).le⟩)]
        exact S.p_top d.variation _
      rw [u.slope.off _ (fun H ↦ i.not_ge H.1),abs_zero]
      exact strip_pos (by norm_num) _
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left l n)

theorem p_shift {z : ℝ} (p : 0 ≤ z) : Stationary.size (inc u.p z) ≤ 24*z := by
  have G := inc_piece u.primal p
  obtain ⟨I,Q⟩ := size_corr u.slope G
  obtain ⟨J,T⟩ := two_sides I (AtZero.start d) p
  have E := integral_mono ((inc_piece u.slope p).integrable.abs.const_mul u.a)
    ((G.integrable.abs.add J).add ((strip_int _ _ _).const_mul u.a)) (p_point d p)
  rw [integral_const_mul,integral_add' (G.integrable.abs.add J) ((strip_int _ _ _).const_mul _),
    integral_add' G.integrable.abs J,integral_const_mul,strip_eval (sub_le_self _ p)] at E
  have C := T.trans (Q.trans (mul_le_mul (p_area d) (h_shift d p) (Stationary.size_nonneg _) (by norm_num)))
  have F := mul_le_mul_of_nonneg_right (atom_band d).1 (Stationary.size_nonneg (inc u.p z))
  have U := mul_le_mul_of_nonneg_right (atom_band d).2 p
  have V := h_shift d p
  unfold Stationary.size at F C V ⊢
  linarith only [F,E,C,U,V,p]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.p_area
#check @Reserve.h_shift
#check @Reserve.p_point
#check @Reserve.p_shift
#print axioms Reserve.p_area
#print axioms Reserve.h_shift
#print axioms Reserve.p_point
#print axioms Reserve.p_shift
