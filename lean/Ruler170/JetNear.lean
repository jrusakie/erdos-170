module

public import Ruler170.JetUniform

/-!
# Bounds used in the error analysis of every convolution
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def evalT (u : Train) (s : ℤ) (x : ℝ) := read u x / s

structure Near (u : Train) (s : ℤ) (f : ℝ → ℝ) (M e : ℝ) : Prop where
  meas : Measurable f
  left : ∀ x < 0, f x = 0
  size : ∀ x ≤ 2, |f x| ≤ M
  nonneg : 0 ≤ e
  close : ∀ᵐ x ∂volume, x ≤ (2:ℝ) → |evalT u s x - f x| ≤ e

theorem vanishes (u : Train) (s : ℤ) (x : ℝ) (a : x < 0) : evalT u s x = 0 := by
  suffices H : read u x = 0 by rw [evalT,H,zero_div]
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [read_cons,atom,ite_eq_right (a.trans_le (edge_pos p.1)).not_ge,ih,add_zero]

theorem near {f : Data} (v : Good f) (r : Bool) :
    Near (source f r false) S (fun x ↦ f.val (point r x)) 6 1e-70 := by
  refine ⟨?_,?_,fun x _ ↦ v.bounded _,by norm_num,?_⟩
  · apply f.meas.comp
    cases r
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  · intro x l
    apply Data.off v.valid
    cases r
    · exact fun h ↦ not_le.mpr (l.trans (show 0 < Ruler170.Stationary.b₀ by norm_num [Ruler170.Stationary.b₀])) h.1
    exact fun h ↦ not_le.mpr (show 1 < 1-x by linarith) h.2
  filter_upwards [ae_regular r] with x p
  intro t
  exact uniform v r false t (fun u i ↦
    let a := Chain.inside (Data.ok v.valid) i
    grid_free a.2.1 a.2.2 r p)

theorem aligned {f : Data} (v : Good f) {x : ℝ} (p : x ≤ 1) :
    |evalT (source f false true) S x - f.val x| ≤ 1e-70 :=
  uniform v false true (p.trans (by norm_num)) (fun u _ ↦ closed u x p)

theorem move_ae (t : ℝ) {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (t-x) :=
  ((measurePreserving_add_left volume t).comp
    (Measure.measurePreserving_neg volume)).quasiMeasurePreserving.ae h

end

end Ruler170.Jets
#print axioms Ruler170.Jets.near
