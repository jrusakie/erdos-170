module

public import Ruler170.Correlation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A closed box for a scalar and a bounded Borel function

The use of pointwise ℓ∞ instead of an almost-everywhere quotient is essential.
The map can be specified by linear equations, with existence and a Lipschitz
bound for all possible outputs. No choice of a particular inverse is needed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Ruler170.Stationary

structure Box (s r x : ℝ) (f : ℝ → ℝ) : Prop where
  piece : Piece s f
  scalar : |x| ≤ r
  func : ∀ t, |f t| ≤ r

namespace Box
variable {s r x : ℝ} {f : ℝ → ℝ}

theorem mono (h : Box s r x f) {r' : ℝ} (le : r ≤ r') : Box s r' x f :=
  ⟨h.piece,h.scalar.trans le,fun t ↦ (h.func t).trans le⟩

private abbrev Family := lp (fun _ : ℝ ↦ ℝ) ∞
private abbrev World := ℝ × Family

private def domain (s r : ℝ) : Set World := {z | Box s r z.1 z.2}

private theorem closed (s r : ℝ) : IsClosed (domain s r) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u p hu hp
  have E (n) : Box s r (u n).1 (u n).2 := hu n
  have ev (t : ℝ) : Tendsto (fun n ↦ (u n).2 t) atTop (𝓝 (p.2 t)) := by
    have hc : Continuous (fun z : Family ↦ z t) := (lp.lipschitzWith_one_eval ∞ t).continuous
    exact (hc.tendsto p.2).comp hp.snd_nhds
  have lim : Tendsto (fun n ↦ ⇑(u n).2) atTop (𝓝 ⇑p.2) := tendsto_pi_nhds.mpr ev
  have bd (t : ℝ) : |p.2 t| ≤ r := le_of_tendsto (ev t).abs (Eventually.of_forall fun n ↦ (E n).func t)
  refine ⟨⟨measurable_of_tendsto_metrizable (fun n ↦ (E n).piece.meas) lim,
    ⟨r,bd⟩,?_⟩,le_of_tendsto hp.fst_nhds.abs (Eventually.of_forall fun n ↦ (E n).scalar),bd⟩
  intro t ht
  have hz : Tendsto (fun n ↦ (u n).2 t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n ↦ ((E n).piece.off t ht).symm
  exact tendsto_nhds_unique (ev t) hz

private def pack (h : Box s r x f) : domain s r :=
  ⟨(x,⟨f,memℓp_infty ⟨r,by
    rintro _ ⟨t,rfl⟩
    change ‖f t‖ ≤ r
    rw [Real.norm_eq_abs]
    exact h.func t⟩⟩),h⟩

private theorem close (u v : domain s r) {d : ℝ} :
    dist u v ≤ d ↔ |u.val.1-v.val.1| ≤ d ∧ ∀ t, |u.val.2 t - v.val.2 t| ≤ d := by
  change dist u.val v.val ≤ d ↔ _
  rw [Prod.dist_eq,Real.dist_eq,max_le_iff,dist_eq_norm]
  refine and_congr_right fun _ ↦ ⟨fun h t ↦ ?_,fun h ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u.val.2-v.val.2) t).trans h
  · refine lp.norm_le_of_forall_le' d (fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact h t

/-- An inhabited graph which is contractive in the two coordinates has
exactly one fixed point, with its point values specified everywhere. -/
theorem solve (s r : ℝ) (hr : 0 ≤ r)
    (R : ℝ → (ℝ → ℝ) → ℝ → (ℝ → ℝ) → Prop)
    (output : ∀ x f, Box s r x f → ∃ y g, Box s r y g ∧ R x f y g)
    (k : ℝ) (hk : 0 ≤ k) (hlt : k < 1)
    (lip : ∀ x f x' f' y g y' g', Box s r x f → Box s r x' f' →
      Box s r y g → Box s r y' g' → R x f y g → R x' f' y' g' →
      ∀ d : ℝ, 0 ≤ d → |x-x'| ≤ d → (∀ t, |f t - f' t| ≤ d) →
      |y-y'| ≤ k*d ∧ ∀ t, |g t - g' t| ≤ k*d) :
    ∃ x f, Box s r x f ∧ R x f x f ∧
      ∀ y g, Box s r y g → R y g y g → y = x ∧ g = f := by
  have zero : Box s r 0 0 := ⟨Piece.zero s,by simpa,fun _ ↦ by simpa⟩
  let : Nonempty (domain s r) := ⟨pack zero⟩
  let : CompleteSpace (domain s r) := completeSpace_coe_iff_isComplete.mpr (closed s r).isComplete
  have ex (p : domain s r) : ∃ q : domain s r, R p.val.1 p.val.2 q.val.1 q.val.2 := by
    obtain ⟨y,g,b,e⟩ := output p.val.1 p.val.2 p.property
    exact ⟨pack b,e⟩
  choose T hT using ex
  have bound (p p' q q' : domain s r)
      (e : R p.val.1 p.val.2 q.val.1 q.val.2) (e' : R p'.val.1 p'.val.2 q'.val.1 q'.val.2) :
      dist q q' ≤ k*dist p p' := by
    obtain ⟨h,h'⟩ := (close p p').mp le_rfl
    exact (close q q').mpr (lip _ _ _ _ _ _ _ _ p.property p'.property q.property q'.property
      e e' _ dist_nonneg h h')
  have ct : ContractingWith (⟨k,hk⟩ : ℝ≥0) T :=
    ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun p p' ↦
      bound _ _ _ _ (hT p) (hT p')⟩
  let u := ct.fixedPoint T
  have hu : T u = u := ct.fixedPoint_isFixedPt
  have rel := hT u
  rw [hu] at rel
  refine ⟨u.val.1,u.val.2,u.property,rel,?_⟩
  intro y g b eg
  let v := pack b
  have vfix : T v = v := by
    have hd := bound v v (T v) v (hT v) eg
    rw [dist_self, mul_zero] at hd
    exact dist_le_zero.mp hd
  have vu : v = u := ct.fixedPoint_unique vfix
  exact ⟨congrArg (fun z : domain s r ↦ z.val.1) vu,
    congrArg (fun z : domain s r ↦ ⇑z.val.2) vu⟩

end Box
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Box.solve
