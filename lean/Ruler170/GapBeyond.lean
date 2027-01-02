module

public import Ruler170.GapEnds

/-! Prolongación corta de la adjunta y su respuesta mediante tres convoluciones interiores. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

variable {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)

theorem convolve_inner {f : ℝ → ℝ} (F : Piece b f) (z : Test) (v : ℝ → ℝ)
    (e : ∀ s ∈ Icc (0:ℝ) 1, z.val s = v s) {x : ℝ} (hx : x ∈ Icc (1:ℝ) (1+b)) :
    (right (signed f F.integrable) z).val x = Jets.conv f v x := by
  let T : Test := ⟨f,F.meas,F.bdd⟩
  rw [AtZero.low_eval (f := T) F.integrable,Jets.conv]
  apply integral_congr_ae
  filter_upwards with y
  change f y * z.val (x-y) = f y * v (x-y)
  by_cases k : y ∈ Icc b 1
  · rw [e _ ⟨by linarith only [hx.1,k.2],by linarith only [hx.2,k.1]⟩]
  rw [F.off _ k,zero_mul,zero_mul]

def extendCalc (a β U V J : ℝ) :=
  (a-β)/a^2*(1-U) + β/a*(J-V)

theorem extendCalc_eq {a β U V J W Y : ℝ} (ha : 0 < a)
    (hw : a*W+U = 1) (hy : a*Y+J = W+V) :
    W-β*Y = extendCalc a β U V J := by
  unfold extendCalc
  field_simp
  linear_combination (a-β)*hw - a*β*hy

def beyond (a β : ℝ) (h w g y : ℝ → ℝ) (x : ℝ) :=
  extendCalc a β (Jets.conv h w x) (Jets.conv g w x) (Jets.conv h y x)

theorem beyond_eq (β : ℝ) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 1.16) :
    (basisOf S P β).adjusted.val x = beyond a β h w g (Yinside S P) x := by
  have B := axis_bounds S.1.start
  have r : x ∈ Icc (1:ℝ) (1+b) := ⟨hx.1,by linarith only [B.1,hx.2]⟩
  have d : x ∈ Icc b 1.2 := ⟨by linarith only [B.2,hx.1],by linarith only [hx.2]⟩
  have z (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) := S.extension_on hy.1 hy.2
  have c := S.extension_recurrence _ d
  have e := (S.answerY_ok P).eqn x d
  have v := convolve_inner S.1.piece S.extension w z r
  let H : Test := ⟨h,S.1.measurable,S.1.bdd⟩
  rw [AtZero.low_eval (f := H) S.1.integrable] at v
  change (∫ y, h y * S.extension.val (x-y)) = _ at v
  rw [v] at c
  rw [S.stencil_tail (fun y hy ↦ (S.answerY_ok P).off _ (fun j ↦ hy.not_ge j.1)) hx.1,
    convolve_inner S.1.piece _ (Yinside S P) (fun _ k ↦ (Y_eq S P k.2).symm) r,
    responseLoad,add_val,convolve_inner P.piece _ w z r] at e
  exact extendCalc_eq S.1.atom_pos c e

theorem D_back (β : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.16) :
    fixedD β (-t) = Stationary.corr (h + β • g) (w - β • Yinside S P) t +
      (1/a - β/a^2) * ∫ x in Ioc 1 (1+t), beyond a β h w g (Yinside S P) x := by
  rw [fixedD,basis,basis_exists.choose_spec S P,(solution_ends S P β).backward ht,
    adjust_inside,shape_last _ _ _ ⟨by linarith only [S.1.start_pos],le_rfl⟩]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  exact beyond_eq S P β ⟨hx.1.le,by linarith only [ht.2,hx.2]⟩

theorem D_front (β : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.271) :
    fixedD β t = Stationary.corr (w - β • Yinside S P) (h + β • g) t := by
  rw [fixedD,basis,basis_exists.choose_spec S P,(solution_ends S P β).forward ht,adjust_inside]
  rfl

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.convolve_inner
#check @Gap.beyond_eq
#check @Gap.D_back
#check @Gap.D_front
#print axioms Gap.convolve_inner
#print axioms Gap.beyond_eq
#print axioms Gap.D_back
#print axioms Gap.D_front
