module

public import Ruler170.ReserveWave

/-! Los dos saltos se toman con desigualdad estricta para incluir leyes atómicas. -/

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



def stepBelow (b : ℝ) := Branches.window (Iio b) measurableSet_Iio

theorem stepBelow_eq (b x : ℝ) : (stepBelow b).val x = if x < b then 1 else 0 := by
  change (Iio b).indicator (fun _ ↦ (1:ℝ)) x = _
  simp only [indicator,mem_Iio]

variable {u : Front} {B : Source} (d : Domain B u) (e : Extended u) {x : ℝ}

theorem centered (f : Test) (h : x ≤ 1.2) :
    (u.center f).val x = if x < u.b then 0 else f.val x - f.val u.b := by
  change (Icc u.b 1.2).indicator (f - fixed (f.val u.b)).val x = _
  split
  · next l => rw [indicator_of_notMem (show x ∉ Icc u.b 1.2 from fun a ↦ l.not_ge a.1)]
  next l =>
    rw [indicator_of_mem (show x ∈ Icc u.b 1.2 from ⟨le_of_not_gt l,h⟩),sub_val,fixed_val]

theorem adjoint_drop (e : Extended u) (h : x ∈ Icc (0:ℝ) 1.2) :
    (u.a • u.Y - u.W - u.Z₁).val x =
      u.zeta.val u.b - u.zeta.val u.b * (stepBelow u.b).val x := by
  rw [sub_val,sub_val,scale_val,Front.Z₁,centered _ h.2,stepBelow_eq]
  split
  · next l =>
      rw [e.offW _ (fun g ↦ l.not_ge (by rw [abs_of_nonneg h.1] at g; exact g.1)),
        e.offY _ (fun g ↦ l.not_ge g.1)]
      ring
  next l =>
    rw [Front.zeta,sub_val]
    linarith only [e.response x ⟨le_of_not_gt l,h.2⟩]

theorem primal_drop (h : x ≤ 1.2) :
    (u.cross - u.X₁).val x =
      u.cross.val u.b - u.cross.val u.b * (stepBelow u.b).val x := by
  rw [sub_val,Front.X₁,centered _ h,stepBelow_eq]
  split
  · next l =>
      have w : x ∉ Icc u.b 1 := fun a ↦ l.not_ge a.1
      rw [show u.cross.val x = 0 by
        change u.h x + u.a*u.p x = 0
        rw [u.primal.off x w,u.slope.off x w,mul_zero,add_zero]]
      ring
  ring

def prob (u : Front) := mean u.law (stepBelow u.b)

include d

theorem shifted {f : Test} {a : ℝ} (h : x ∈ Icc (u.b-0.11) 1.11)
    (hf : ∀ t ∈ Icc (0:ℝ) 1.2, f.val t = a - a*(stepBelow u.b).val t) :
    (mean u.law f).val x = a - a*(prob u).val x := by
  obtain ⟨_,S⟩ := d.stationary
  have b := (axis_bounds S.1.start).1
  rw [prob,mean_apply,mean_apply,← integral_const_mul]
  have A : (∫ _ : ℝ, a ∂u.law) = a := by rw [integral_const,d.mass,one_smul]
  refine Eq.trans ?_ (congrArg (· - _) A)
  rw [← integral_sub (integrable_const _) ((mean_int u.law (stepBelow u.b) x).const_mul a)]
  refine integral_congr_ae (d.support.mono fun z hz ↦ hf _ ?_)
  exact ⟨by linarith only [b,h.1,hz.2],by linarith only [h.2,hz.1]⟩

theorem low_val (e : Extended u) (h : x ∈ Icc (u.b-0.11) 1.11) :
    (lowWave u).val x = -u.zeta.val u.b * (prob u).val x +
      (if x < u.b then u.zeta.val u.b - u.zeta.val x else 0) := by
  have P := shifted d (f := u.a • u.Y - u.W - u.Z₁) h (fun _ hx ↦ adjoint_drop e hx)
  rw [Means.sub,sub_val] at P
  rw [lowWave,Front.loA,sub_val,sub_val,sub_val]
  have C : u.Z₁.val x = if x < u.b then 0 else u.zeta.val x - u.zeta.val u.b :=
    centered _ (h.2.trans (by norm_num))
  split
  · next a =>
      rw [ite_eq_left a] at C
      linarith only [C,P]
  next a =>
    rw [ite_eq_right a] at C
    linarith only [C,P]

theorem up_val (h : x ∈ Icc (u.b-0.11) 1.11) :
    (upWave u).val x = -u.cross.val u.b * (prob u).val x +
      (if x < u.b then (tau u).val x + u.cross.val u.b else 0) := by
  have P := shifted d (f := u.cross - u.X₁) h (fun _ hx ↦ primal_drop hx.2)
  rw [Means.sub,sub_val] at P
  rw [upWave,Front.hiA,sub_val,add_val,sub_val]
  have C : u.X₁.val x = if x < u.b then 0 else u.cross.val x - u.cross.val u.b :=
    centered _ (h.2.trans (by norm_num))
  split
  · next a =>
      rw [ite_eq_left a] at C
      linarith only [P,C]
  next a =>
    rw [ite_eq_right a] at C
    have H : u.cross.val x + (tau u).val x = 0 := by
      rw [tau_val]
      exact AtZero.extended d x (le_of_not_gt a)
    linarith only [P,C,H]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.adjoint_drop
#check @Reserve.primal_drop
#check @Reserve.low_val
#check @Reserve.up_val
#print axioms Reserve.adjoint_drop
#print axioms Reserve.primal_drop
#print axioms Reserve.low_val
#print axioms Reserve.up_val
