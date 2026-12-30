module

public import Ruler170.CenterBump

/-! Control simultáneo de altura y masa para cualquier suma finita de rampas. -/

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

namespace Kink

theorem line_cont (q : Polygon.Nodes) : Continuous (Polygon.line q) := by
  induction q with
  | nil =>
    change Continuous (fun x : ℝ ↦ Polygon.line [] x)
    simp only [Polygon.line]
    exact continuous_const
  | cons z q ih =>
    obtain ⟨i,k⟩ := z
    change Continuous (fun x : ℝ ↦ Polygon.line ((i,k)::q) x)
    simp only [Polygon.line,Polygon.hinge]
    fun_prop

def size (q : Polygon.Nodes) := (Polygon.full q:ℝ) / 10^7

theorem size_cons (i : ℕ) (k : ℤ) (q : Polygon.Nodes) :
    size ((i,k)::q) = |Polygon.coeff k| + size q := by
  rw [size,size,Polygon.full,Int.cast_add,Int.cast_abs,add_div,Polygon.coeff,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 10^7)]

theorem size_nonneg (q : Polygon.Nodes) : 0 ≤ size q := by
  induction q with
  | nil => simp [size,Polygon.full]
  | cons z q ih =>
    obtain ⟨i,k⟩ := z
    rw [size_cons]
    exact add_nonneg (abs_nonneg _) ih

def drift (u : Front) (q : Polygon.Nodes) := diffMean u (Polygon.line q)

theorem drift_nil (u : Front) : drift u [] = fun _ ↦ 0 := by
  funext x
  simp [drift,diffMean,Polygon.line]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem drift_cons (i : ℕ) (k : ℤ) (q : Polygon.Nodes) :
    drift u ((i,k)::q) = fun x ↦ Polygon.coeff k * bump u (Polygon.place i) x + drift u q x := by
  funext x
  have g : Continuous (Polygon.hinge (Polygon.place i)) := by unfold Polygon.hinge; fun_prop
  have f : Continuous (fun z : ℝ ↦ Polygon.line q (x-z)) :=
    (line_cont q).comp (continuous_const.sub continuous_id')
  have e : Continuous (fun z : ℝ ↦ Polygon.hinge (Polygon.place i) (x-z)) :=
    g.comp (continuous_const.sub continuous_id')
  rw [← ramp d]
  unfold drift diffMean
  simp only [Polygon.line]
  rw [integral_add ((Gap.law_int d e).const_mul _)
    (Gap.law_int d f),integral_const_mul]
  ring

theorem drift_int (l r : ℝ) (q : Polygon.Nodes) : IntegrableOn (drift u q) (Ioc l r) := by
  induction q with
  | nil => rw [drift_nil]; exact integrable_const _
  | cons z q ih =>
    obtain ⟨i,k⟩ := z
    rw [drift_cons d]
    exact ((bump_int d _ _ _).const_mul _).add ih

theorem drift_height (q : Polygon.Nodes) (x : ℝ) :
    |drift u q x| ≤ size q * (√(2*u.V)/2) := by
  induction q with
  | nil => simp [drift_nil,size,Polygon.full]
  | cons z q ih =>
    obtain ⟨i,k⟩ := z
    rw [drift_cons d,size_cons,add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_of_nonneg (bump_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (bump_le d _ _) (abs_nonneg _)

theorem drift_mass (l r : ℝ) (q : Polygon.Nodes) :
    (∫ x in Ioc l r, |drift u q x|) ≤ size q * u.V := by
  induction q with
  | nil => simp [drift_nil,size,Polygon.full]
  | cons z q ih =>
    obtain ⟨i,k⟩ := z
    have I := (bump_int d (Polygon.place i) l r).const_mul |Polygon.coeff k|
    have J := (drift_int d l r q).abs
    refine le_trans (b := ∫ x in Ioc l r, |Polygon.coeff k| * bump u (Polygon.place i) x +
      |drift u q x|) ?_ ?_
    · apply integral_mono (drift_int d l r _).abs (I.add J)
      intro x
      rw [drift_cons d]
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_mul,abs_of_nonneg (bump_nonneg ..)]
      rfl
    rw [integral_add I J,integral_const_mul,size_cons,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (bump_mass d _ l r) (abs_nonneg _)) ih

end Kink

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Kink.drift_cons
#check @Wide.Kink.drift_int
#check @Wide.Kink.drift_height
#check @Wide.Kink.drift_mass
#print axioms Wide.Kink.drift_cons
#print axioms Wide.Kink.drift_int
#print axioms Wide.Kink.drift_height
#print axioms Wide.Kink.drift_mass
