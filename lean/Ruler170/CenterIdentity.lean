module

public import Ruler170.PriceAllFour
public import Ruler170.CenterLine

/-! Lectura de los dos perfiles centrados como correlaciones y convoluciones interiores. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary Ruler170.Jets.Ranges

theorem both_inner {b : ℝ} (f : Test) (F : Stationary.Piece b f.val)
    (z : Test) (y : ℝ → ℝ) (hy : ∀ x ≤ 1, z.val x = y x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1+b)) :
    (Borel.both (signed f.val F.integrable) z).val t =
      Stationary.corr y f.val t + Jets.conv y f.val t := by
  rw [Borel.both,add_val,← first_at z f F.integrable,← second_at z f F.integrable,
    Stationary.corr,Jets.conv,dot,dot]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change z.val x * f.val (x- -t) = y x * f.val (x+t)
    rw [sub_neg_eq_add]
    rcases le_or_gt x 1 with h|h
    · rw [hy x h]
    rw [F.off _ (fun H ↦ (by linarith only [ht.1,h,H.2] : False)),mul_zero,mul_zero]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mirrorAt_apply]
  rcases le_or_gt x 1 with h|h
  · rw [hy x h]
  rw [F.off _ (fun H ↦ (by linarith only [ht.2,h,H.1] : False)),mul_zero,mul_zero]

theorem right_inner {b : ℝ} (f : Test) (F : Stationary.Piece b f.val)
    (hb : 0 < b) (z : Test) {w : ℝ → ℝ} (g : Stationary.Piece b w)
    (hw : ∀ x, |x| ≤ 1 → z.val x = w |x|)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1+b)) :
    (right (signed f.val F.integrable) z).val t =
      Stationary.corr w f.val t + Jets.conv w f.val t := by
  let W : Test := ⟨w,g.meas,g.bdd⟩
  rw [← both_inner f F W w (fun _ _ ↦ rfl) ht,Borel.both,add_val,
    ← left_read,← right_read,← right_read,← read_add,signed_read,signed_read]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Icc b 1
  · rw [mirrorAt_apply,add_val,mirrorAt_apply,
      hw _ (abs_le.mpr ⟨by linarith only [ht.1,hx.2],by linarith only [ht.2,hx.1]⟩)]
    change f.val x * w |t-x| = f.val x * (w (x-t) + w (t-x))
    rcases le_total x t with k|k
    · rw [abs_of_nonneg (sub_nonneg.mpr k), g.off (x-t)
        (fun H ↦ (by linarith only [H.1,hb,k] : False)),zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr k),neg_sub,g.off (t-x)
      (fun H ↦ (by linarith only [H.1,hb,k] : False)),add_zero]
  rw [F.off _ hx,zero_mul,zero_mul]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem cross_eq {t : ℝ} (h : u.b ≤ t) :
    u.cross.val t = -(Stationary.corr u.h u.p t + Stationary.corr u.p u.h t) := by
  change u.h t + u.a * u.p t = _
  exact eq_neg_of_add_eq_zero_left (AtZero.extended d t h)

theorem zeta_eq {w : ℝ → ℝ} (S : Stationary.Solution u.a u.b u.h w)
    {t : ℝ} (h : t ∈ Icc (0:ℝ) 1.16) :
    u.zeta.val t = (Stationary.corr w u.p t + Jets.conv w u.p t) -
      (Stationary.corr (Gap.Yinside S d.variation) u.h t +
        Jets.conv (Gap.Yinside S d.variation) u.h t) := by
  have b := (begin_bound d).1
  have e : t ∈ Icc (0:ℝ) (1+u.b) := ⟨h.1,by linarith only [h.2,b]⟩
  have P := d.variation
  have Y : ∀ x ≤ 1, u.Y.val x = Gap.Yinside S P x := by
    intro x g
    rw [exactSource_eq A Z S P] at d
    rw [d.second,Gap.Y_eq S P g]
    rfl
  have W : ∀ x, |x| ≤ 1 → u.W.val x = w |x| := by
    rw [exactSource_eq A Z S P] at d
    rw [d.first]
    exact S.extension_agrees
  rw [Front.zeta,sub_val]
  exact congrArg₂ (· - ·)
    (right_inner u.pT u.slope (AtZero.start d) u.W S.2.1.piece W e)
    (both_inner u.hT u.primal u.Y _ Y e)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.both_inner
#check @Wide.right_inner
#check @Wide.cross_eq
#check @Wide.zeta_eq
#print axioms Wide.both_inner
#print axioms Wide.right_inner
#print axioms Wide.cross_eq
#print axioms Wide.zeta_eq
