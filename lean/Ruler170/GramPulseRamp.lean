module

public import Ruler170.GramBandFive

/-! El pulso de la malla como diferencia exacta de tres rampas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

def ramp (t : ℝ) := (Icc b₀ t).indicator (fun y ↦ exp (-2*y)*(t-y))

def stopExp (t : ℝ) :=
  if b₀ ≤ t then (2*(t-b₀)-1)*exp (-2*b₀) + exp (-2*t) else 0

theorem ramp_int (t : ℝ) : Integrable (ramp t) := by
  have C : Continuous (fun y : ℝ ↦ exp (-2*y)*(t-y)) := by fun_prop
  have p : IntegrableOn (fun y ↦ exp (-2*y)*(t-y)) (Icc b₀ t) := C.integrableOn_Icc
  exact (integrable_indicator_iff measurableSet_Icc).mpr p

theorem ramp_integral (t : ℝ) : (∫ y, ramp t y) = stopExp t / 4 := by
  unfold ramp stopExp
  rw [integral_indicator measurableSet_Icc]
  split
  · rename_i h
    let P (y : ℝ) := exp (-2*y)*(1-2*(t-y))/4
    have D (y : ℝ) : HasDerivAt P (exp (-2*y)*(t-y)) y := by
      have g := hasDerivAt_id' y
      unfold P
      convert (((g.const_mul (-2)).exp.mul
        (((g.const_sub t).const_mul 2).const_sub 1)).div_const 4) using 1
      ring
    have C : Continuous (fun y : ℝ ↦ exp (-2*y)*(t-y)) := by fun_prop
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ D y) (C.intervalIntegrable _ _)]
    unfold P
    ring
  rename_i h
  rw [Icc_eq_empty_of_lt (lt_of_not_ge h),setIntegral_empty,zero_div]

theorem ramp_zero {s t : ℝ} (p : s < b₀ ∨ t ≤ s) : ramp t s = 0 := by
  by_cases e : s ∈ Icc b₀ t
  · have st : t = s := le_antisymm (p.resolve_left e.1.not_gt) e.2
    rw [ramp,indicator_of_mem e,st,sub_self,mul_zero]
  exact indicator_of_notMem e _

theorem ramp_val {s t : ℝ} (l : b₀ ≤ s) (h : s ≤ t) :
    ramp t s = exp (-2*s)*(t-s) := indicator_of_mem (show s ∈ Icc b₀ t from ⟨l,h⟩) _

theorem ramps_at {z s : ℝ} (l : 0 ≤ z) (u : z+dx ≤ 1) :
    (zone z).indicator (fun y ↦ both y * linear (portion z y)) s =
    (ramp (z+dx) s - 2*ramp z s + ramp (z-dx) s)/2 := by
  have dx0 := dx_pos
  by_cases p : s ∈ zone z
  · rw [indicator_of_mem p,linear,portion,both]
    have h : -s ∉ Icc b₀ 1 := fun e ↦ by
      have d : dx < b₀ := by norm_num [dx,b₀]
      linarith only [e.1,p.1,l,d]
    change ((Icc b₀ 1).indicator (fun y ↦ exp (-2*y)) s +
      (Icc b₀ 1).indicator (fun y ↦ exp (-2*y)) (-s))/2 * _ = _
    rw [indicator_of_notMem h,ramp_zero (Or.inr p.1.le)]
    rcases lt_or_ge s b₀ with a|a
    · rw [indicator_of_notMem (show s ∉ Icc b₀ 1 from fun g ↦ a.not_ge g.1),
        ramp_zero (Or.inl a),ramp_zero (Or.inl a)]
      ring
    rw [indicator_of_mem (show s ∈ Icc b₀ 1 from ⟨a,p.2.le.trans u⟩),ramp_val a p.2.le]
    rcases le_total s z with e|e
    · rw [ramp_val a e,abs_of_nonpos (sub_nonpos.mpr e)]
      ring
    rw [ramp_zero (Or.inr e),abs_of_nonneg (sub_nonneg.mpr e)]
    ring
  rw [indicator_of_notMem p]
  rcases lt_or_ge s b₀ with a|a
  · rw [ramp_zero (Or.inl a),ramp_zero (Or.inl a),ramp_zero (Or.inl a)]
    ring
  rcases le_or_gt s (z-dx) with e|e
  · rw [ramp_val a (show s ≤ z+dx by linarith only [e,dx0]),
      ramp_val a (show s ≤ z by linarith only [e,dx0]),ramp_val a e]
    ring
  have k : z+dx ≤ s := le_of_not_gt fun d ↦ p ⟨e,d⟩
  rw [ramp_zero (Or.inr k),ramp_zero (Or.inr (show z ≤ s by linarith only [k,dx0])),
    ramp_zero (Or.inr e.le)]
  ring

theorem tap_ramps {z : ℝ} (l : 0 ≤ z) (u : z+dx ≤ 1) :
    tap linear both z = (stopExp (z+dx) - 2*stopExp z + stopExp (z-dx))/(8*dx) := by
  rw [tap,← integral_indicator (show MeasurableSet (zone z) from measurableSet_Ioo)]
  simp_rw [ramps_at l u]
  have C : Integrable (fun s ↦ ramp (z+dx) s - 2*ramp z s) :=
    (ramp_int _).sub ((ramp_int _).const_mul _)
  rw [integral_div,integral_add C (ramp_int _),
    integral_sub (ramp_int _) ((ramp_int _).const_mul _),integral_const_mul,
    ramp_integral,ramp_integral,ramp_integral]
  ring

end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace
#check @tap_ramps
#print axioms ramp_integral
#print axioms ramps_at
#print axioms tap_ramps
