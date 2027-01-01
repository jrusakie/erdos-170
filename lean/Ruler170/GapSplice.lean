module

public import Ruler170.GapSecondDiff

/-! Coste de un salto orientado. La rama derecha fija la convención en el nudo. -/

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

def splice (z : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if z ≤ x then g x else f x

theorem splice_cont {z : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (w : f z = g z) : Continuous (splice z f g) := by
  apply Continuous.if_le hg hf continuous_const continuous_id'
  intro x hx
  change z = x at hx
  exact hx ▸ w.symm

theorem splice_deriv {z x : ℝ} {f g u v : ℝ → ℝ} (hx : x ≠ z)
    (hf : HasDerivAt f (u x) x) (hg : HasDerivAt g (v x) x) :
    HasDerivAt (splice z f g) (splice z u v x) x := by
  rcases hx.lt_or_gt with h|h
  · rw [splice,ite_eq_right h.not_ge]
    apply hf.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact ite_eq_right (not_le.mpr hy)
  rw [splice,ite_eq_left h.le]
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  exact ite_eq_left (le_of_lt hy)

def OneSided (f : ℝ → ℝ) (l r L : ℝ) :=
  ∀ x y : ℝ, l ≤ x → x ≤ y → y ≤ r → f y - f x ≤ L*(y-x)

theorem oneSided_of_deriv {f : ℝ → ℝ} {l r L : ℝ} (hf : Continuous f)
    (e : ∀ x ∈ Icc l r, ∃ d : ℝ, HasDerivAt f d x ∧ d ≤ L) :
    OneSided f l r L := by
  intro x y hx h hy
  have H : L*x - f x ≤ L*y - f y := by
    refine increasing_avoiding (f := fun z ↦ L*z - f z) (by fun_prop) [] h ?_
    intro z hz _
    obtain ⟨d,hd,w⟩ := e z ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩
    exact ⟨_,((hasDerivAt_id' z).const_mul L).sub hd, by simpa using sub_nonneg.mpr w⟩
  linarith only [H]

theorem splice_speed {f g : ℝ → ℝ} {z h L J : ℝ} (j : 0 ≤ J)
    (hf : OneSided f (-0.16) z L) (hg : OneSided g z h L) (w : g z - f z ≤ J) :
    Speed (splice z f g) h L J := by
  intro x y a b c
  unfold splice
  by_cases u : z ≤ x
  · rw [ite_eq_left (u.trans b),ite_eq_left u]
    exact (hg x y u b c).trans (le_add_of_nonneg_right j)
  rw [ite_eq_right u]
  split_ifs with v
  · linarith only [hf x z a (le_of_not_ge u) le_rfl,hg z y le_rfl v c,w]
  · exact (hf x y a b (le_of_not_ge v)).trans (le_add_of_nonneg_right j)

theorem bend_of_speed {f g : ℝ → ℝ} (hf : Continuous f) (d : Link f g)
    (e : Speed (-g) 0.16 10 0.0066) : Bend f 0.000001 := by
  intro s hs z hz
  have H : 2*f s - 10*z^2 - 0.0066*|z| ≤ f (s+z)+f (s-z) := by
    apply symm_sum hf [-s,s]
    intro v hv hn
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    have a := hv.2.trans (abs_lt.mpr hz)
    have b : s+v ≤ 0.16 := by linarith only [hs.2,a]
    have c : s-v ≤ 0.16 := by linarith only [hs.2,hv.1]
    have k : 0.16 < b₀ := by norm_num [b₀]
    refine ⟨_,_,d _ (fun h ↦ hn.1 (by linarith only [h])) (b.trans_lt k).ne,
      d _ (fun h ↦ hn.2 (by linarith only [h])) (c.trans_lt k).ne,?_⟩
    have q := e (s-v) (s+v) (by linarith only [hs.1,a]) (by linarith only [hv.1]) b
    simp only [Pi.neg_apply] at q
    linarith only [q]
  linarith only [H]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.splice_speed
#check @Gap.bend_of_speed
#print axioms Gap.splice_speed
#print axioms Gap.bend_of_speed
