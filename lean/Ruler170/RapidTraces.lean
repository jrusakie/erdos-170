module

public import Ruler170.ExactCurve

/-!
# Relating endpoint conventions

A sheet takes its right trace at interior knots and its left trace at one.
Use the same side for the entire curve, so cancellation at repeated cuts
survives the change. Estimates transfer against any continuous target.
-/

@[expose] public section
open Real Set Filter
open scoped Topology
noncomputable section
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial

def side (x : ℝ) : Filter ℝ := if x < 1 then 𝓝[>] x else 𝓝[<] x

theorem side_le (x : ℝ) : side x ≤ 𝓝 x := by
  unfold side
  split <;> exact nhdsWithin_le_nhds

theorem side_ne (x : ℝ) : (side x).NeBot := by
  unfold side
  split <;> infer_instance

theorem side_mem {s x : ℝ} (hs : s < 1) (hx : x ∈ Icc s 1) :
    ∀ᶠ t in side x, t ∈ Icc s 1 := by
  rw [side]
  split
  · next h =>
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds h).filter_mono (nhdsWithin_le_nhds (s := Ioi x))] with t ht hu
    exact ⟨hx.1.trans (le_of_lt (show x < t from ht)),hu.le⟩
  next h =>
    have e : s < x := hs.trans_le (le_of_not_gt h)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds e).filter_mono (nhdsWithin_le_nhds (s := Iio x))] with t ht hu
    exact ⟨hu.le,(show t < x from ht).le.trans hx.2⟩

theorem cut_on {c : Cut} {x : ℝ} (h : (c.x:ℝ) < x) : c.onR x := by
  rw [Cut.onR]
  split
  · exact h.le
  exact h

theorem side_cut (c : Cut) {x : ℝ} (hx : x ≤ 1) :
    ∀ᶠ t in side x, c.onR t ↔ (c.x < 1 ∧ (c.x:ℝ) ≤ x) := by
  rcases lt_trichotomy (c.x:ℝ) x with lt|eq|gt
  · have u : c.x < 1 := by exact_mod_cast lt.trans_le hx
    filter_upwards [(eventually_gt_nhds lt).filter_mono (side_le x)] with t h
    exact iff_of_true (cut_on h) ⟨u,lt.le⟩
  · rw [side]
    split
    · next h =>
      have u : c.x < 1 := by exact_mod_cast eq.trans_lt h
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (cut_on (eq.trans_lt (show x < t from ht))) ⟨u,eq.le⟩
    next h =>
      have u : ¬ c.x < 1 := by
        intro u
        exact h (eq.symm.trans_lt (by exact_mod_cast u))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_false (fun k ↦ (show t < x from ht).not_ge (eq.ge.trans (cut_le k)))
        (fun k ↦ u k.1)
  filter_upwards [(eventually_lt_nhds gt).filter_mono (side_le x)] with t h
  exact iff_of_false (fun k ↦ h.not_ge (cut_le k)) (fun k ↦ gt.not_ge k.2)

def edgeVal (j : Gate) (x : ℝ) : ℝ :=
  if j.cut.x < 1 ∧ (j.cut.x:ℝ) ≤ x then j.p.val x else 0

def traceVal : Curve → ℝ → ℝ
  | [],_ => 0
  | j::u,x => edgeVal j x + traceVal u x

theorem continuous_poly (p : Poly) : Continuous p.val := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    change Continuous (fun x : ℝ ↦ (a:ℝ) + x * Poly.val p x)
    exact continuous_const.add (continuous_id.mul ih)

theorem gate_limit (j : Gate) {x : ℝ} (hx : x ≤ 1) :
    Tendsto j.val (side x) (𝓝 (edgeVal j x)) := by
  by_cases h : j.cut.x < 1 ∧ (j.cut.x:ℝ) ≤ x
  · rw [edgeVal,ite_eq_left h]
    apply ((continuous_poly j.p).continuousAt.tendsto.mono_left (side_le x)).congr'
    filter_upwards [side_cut j.cut hx] with t e
    exact (ite_eq_left (e.mpr h)).symm
  rw [edgeVal,ite_eq_right h]
  apply tendsto_const_nhds.congr'
  filter_upwards [side_cut j.cut hx] with t e
  exact (ite_eq_right (mt e.mp h)).symm

theorem curve_limit (f : Curve) {x : ℝ} (hx : x ≤ 1) :
    Tendsto f.val (side x) (𝓝 (traceVal f x)) := by
  induction f with
  | nil => exact tendsto_const_nhds
  | cons j f ih =>
    rw [traceVal]
    exact ((gate_limit j hx).add ih).congr (fun t ↦ (Curve.val_cons f j t).symm)

theorem trace_bound (f : Curve) {s δ : ℝ} {g : ℝ → ℝ} (hs : s < 1)
    (hg : ContinuousOn g (Icc s 1)) (h : ∀ t ∈ Icc s 1, |f.val t - g t| ≤ δ)
    {x : ℝ} (hx : x ∈ Icc s 1) : |traceVal f x - g x| ≤ δ := by
  have := side_ne x
  have G : Tendsto g (side x) (𝓝 (g x)) :=
    (hg x hx).mono_left (le_inf (side_le x) (le_principal_iff.mpr (side_mem hs hx)))
  exact le_of_tendsto ((curve_limit f hx.2).sub G).abs
    ((side_mem hs hx).mono fun t ht ↦ h t ht)

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.trace_bound
