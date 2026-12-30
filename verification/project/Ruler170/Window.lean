module

public import Ruler170.Profile

/-!
# The explicit window, including signed competitors

The definitions use Lebesgue integrals and zero extensions. The quadratic
equation and the printed window force nonnegativity. The proof uses
difference quotients, with a separate charge on a shrinking boundary strip.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

def axis := Icc (0.160103 : ℝ) 0.160297

def quintic (u : ℝ) : ℝ :=
  1.11 + 0.928*u - 0.352*u^2 - 0.149*u^3 + 0.05*u^4 + 0.009*u^5

def model (x : ℝ) : ℝ :=
  if x < 0.1602 then 0 else
  if 0.8398 < x then 1.5959 else quintic (3*x - 3/2)

/-- The first equation in the window. No sign hypothesis on the solution. -/
structure Candidate (a b : ℝ) (h : ℝ → ℝ) : Prop where
  atom : |a - 0.6266| ≤ 0.017
  start : b ∈ axis
  close : ∀ t ∈ Icc (0 : ℝ) 1, |h t - model t| ≤ 0.017
  off : ∀ t, t ∉ Icc b 1 → h t = 0
  cont : ContinuousOn h (Icc b 1)
  boundary : h b = 0
  eqn : ∀ t ∈ Icc b 1, a * h t + phi h t = 1

/-- Bounded Borel solutions of the transpose equation, extended by zero. -/
structure Adjoint (a b : ℝ) (h w : ℝ → ℝ) : Prop where
  bdd : ∃ K : ℝ, ∀ t, |w t| ≤ K
  meas : Measurable w
  off : ∀ t, t ∉ Icc b 1 → w t = 0
  eqn : ∀ x ∈ Icc b 1, a * w x + (∫ t, w t * (h (x-t) + h (x+t))) = 1

def defect (h w : ℝ → ℝ) : ℝ := 1 - ∫ t, w t * h t

def mass (a : ℝ) (h : ℝ → ℝ) : ℝ := a + ∫ t, h t

def Solution (a b : ℝ) (h w : ℝ → ℝ) : Prop :=
  Candidate a b h ∧ Adjoint a b h w ∧ defect h w = 0

/-- A specification of the number using only the three integral equations. -/
def Value (c : ℝ) : Prop :=
  ∃ (a b : ℝ) (h w : ℝ → ℝ), Solution a b h w ∧ c = mass a h

theorem axis_bounds {b : ℝ} (hb : b ∈ axis) : 0.160103 ≤ b ∧ b ≤ 0.160297 := hb

private theorem poly {u : ℝ} (hu : -0.54 ≤ u) (hv : u ≤ 1.02) :
    0.4 ≤ quintic u ∧ quintic u ≤ 1.73 := by
  let B := -0.149 + 0.05*u + 0.009*u^2
  have hh : u^2 ≤ 1.041 := by nlinarith
  have hB : -0.18 ≤ B := by unfold B; nlinarith
  have hB' : B ≤ 0 := by unfold B; linarith
  let r := 0.928 - 0.352*u + u^2*B
  have hr : 0 ≤ r := by
    unfold r
    nlinarith only [hv, hh, mul_le_mul_of_nonneg_left hB (sq_nonneg u)]
  have hs : r ≤ 1.20 := by
    unfold r
    linarith only [hu, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hB']
  rw [show quintic u = 1.11 + u*r by unfold quintic r B; ring]
  rcases le_total u 0 with hn | hp
  · constructor
    · nlinarith only [mul_le_mul_of_nonpos_left hs hn, hu]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg hn hr]
  · have hq : r ≤ 0.928 - 0.352*u :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hB')
    constructor
    · linarith only [mul_nonneg hp hr]
    · nlinarith only [mul_le_mul_of_nonneg_left hq hp, sq_nonneg (u - 29/22)]

namespace Candidate
variable {a b : ℝ} {h : ℝ → ℝ}

theorem atom_pos (p : Candidate a b h) : 0 < a := by linarith [(abs_le.mp p.atom).1]
theorem start_pos (p : Candidate a b h) : 0 < b := by linarith [(axis_bounds p.start).1]
theorem half (p : Candidate a b h) : b < 1 / 2 := by linarith [(axis_bounds p.start).2]

theorem measurable (p : Candidate a b h) : Measurable h := by
  classical
  have e : (Icc b 1).piecewise h (fun _ ↦ (0:ℝ)) = h := by
    ext x
    by_cases hx : x ∈ Icc b 1
    · simp [hx]
    · simp [hx, p.off x hx]
  exact e ▸ p.cont.measurable_piecewise continuousOn_const measurableSet_Icc

theorem integrable (p : Candidate a b h) : Integrable h := by
  have hs : Function.support h ⊆ Icc b 1 :=
    fun x hx ↦ by_contra fun e ↦ hx (p.off x e)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (p.cont.integrableOn_compact isCompact_Icc)

/-- All weights which occur in the difference equation are nonnegative. -/
theorem late (p : Candidate a b h) {t : ℝ} (ht : 2*b ≤ t) :
    0 ≤ h t ∧ h t ≤ 1.75 := by
  by_cases hu : t ≤ 1
  · have hb := (axis_bounds p.start).1
    obtain ⟨hl,hr⟩ := abs_le.mp (p.close t ⟨by linarith, hu⟩)
    unfold model at hl hr
    rw [ite_eq_right (by linarith : ¬ t < 0.1602)] at hl hr
    split_ifs at hl hr with hx
    · constructor <;> linarith
    · obtain ⟨lo,hi⟩ := poly (u := 3*t - 3/2) (by linarith) (by linarith)
      constructor <;> linarith
  · rw [p.off t (fun hx ↦ hu hx.2)]
    norm_num

theorem terminal (p : Candidate a b h) : 0 < h 1 := by
  have h₁ := (abs_le.mp (p.close 1 ⟨by norm_num, le_rfl⟩)).1
  norm_num [model] at h₁
  linarith

theorem bdd (p : Candidate a b h) : ∃ K : ℝ, ∀ t, |h t| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn p.cont
  refine ⟨max K 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc b 1
  · rw [← Real.norm_eq_abs]
    exact (hK t ht).trans (le_max_left _ _)
  · rw [p.off t ht, abs_zero]
    exact le_max_right _ _

private theorem product (p : Candidate a b h) (d t : ℝ) :
    Integrable (fun z ↦ h (z-d) * h (z+t)) := by
  obtain ⟨K,hK⟩ := p.bdd
  refine (p.integrable.comp_add_right t).bdd_mul
    (c := K) (p.integrable.comp_sub_right d).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hK _

private theorem increment (p : Candidate a b h) {d t : ℝ} (hd : 0 ≤ d)
    (ht : t ∈ Icc b (1-d)) :
    a * (h (t+d) - h t) = ∫ z in Icc b (1-b), (h z - h (z-d)) * h (z+t) := by
  have he := p.eqn t ⟨ht.1, by linarith [ht.2]⟩
  have he' := p.eqn (t+d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sh : phi h (t+d) = ∫ z, h (z-d) * h (z+t) := by
    unfold phi
    rw [← integral_sub_right_eq_self (fun x ↦ h x * h (x + (t+d))) d]
    congr 1
    ext x
    rw [show x - d + (t+d) = x+t by ring]
  rw [sh] at he'
  have hi : Integrable (fun z ↦ h z * h (z+t)) := by simpa using p.product 0 t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [sub_mul]
    rw [integral_sub hi (p.product d t)]
    unfold phi at he
    linarith only [he, he']
  · intro z hz
    by_cases hz' : z < b
    · rw [p.off z (fun he ↦ hz'.not_ge he.1),
          p.off (z-d) (fun he ↦ by linarith [he.1]), sub_zero, zero_mul]
    have h₁ : 1-b < z := lt_of_not_ge fun he ↦ hz ⟨le_of_not_gt hz', he⟩
    rw [p.off (z+t) (fun he ↦ by linarith [he.2, ht.1]), mul_zero]

/-- Two secants of opposite signs give two increments with a common,
arbitrarily short step and a uniform lower bound on both absolute slopes. -/
private theorem short (p : Candidate a b h) {y : ℝ} (hy : y ∈ Icc b 1) (neg : h y < 0) :
    ∃ d k s t : ℝ, 0 < d ∧ d ≤ 1-2*b ∧ 0 < k ∧
      s ∈ Icc b (1-d) ∧ t ∈ Icc b (1-d) ∧
      k*d ≤ h (s+d) - h s ∧ h (t+d) - h t ≤ -(k*d) ∧
      (∀ z ∈ Icc b (b+d), |h z| ≤ k / 1000) ∧
      ∀ z ∈ Icc (b+d) (1-b), h (t+d) - h t ≤ h z - h (z-d) ∧
        h z - h (z-d) ≤ h (s+d) - h s := by
  let k := min (h 1) (-h y) / 2
  have hk : 0 < k := half_pos (lt_min p.terminal (neg_pos.mpr neg))
  have hk₁ : 2*k ≤ h 1 := by unfold k; linarith [min_le_left (h 1) (-h y)]
  have hk₂ : 2*k ≤ -h y := by unfold k; linarith [min_le_right (h 1) (-h y)]
  have hc : ContinuousOn (fun x ↦ k*x) (Icc b 1) := by fun_prop
  have ne := nonempty_Icc.mpr (by linarith [p.half] : b ≤ 1)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ne (p.cont.sub hc)
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ne (p.cont.add hc)
  have bu : b < u := lt_of_le_of_ne hu.1 fun e ↦ by
    have hu' : h 1 - k*1 ≤ h u - k*u := hmax ⟨by linarith [p.half], le_rfl⟩
    rw [← e, p.boundary] at hu'
    nlinarith only [hu', hk₁, hk, mul_pos hk p.start_pos]
  have bv : b < v := lt_of_le_of_ne hv.1 fun e ↦ by
    have hv' : h v + k*v ≤ h y + k*y := hmin hy
    rw [← e, p.boundary] at hv'
    nlinarith only [hv', hk₂, hk, mul_pos hk p.start_pos, mul_le_mul_of_nonneg_left hy.2 hk.le]
  obtain ⟨δ, hδ, he⟩ := Metric.continuousWithinAt_iff.mp
    (p.cont b ⟨le_rfl, by linarith [p.half]⟩) (k/1000) (by positivity)
  let d := min (δ/2) (min (1-2*b) (min (u-b) (v-b)))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by linarith [p.half])
    (lt_min (sub_pos.mpr bu) (sub_pos.mpr bv)))
  have hδ' := min_le_left (δ/2) (min (1-2*b) (min (u-b) (v-b)))
  have hdb : d ≤ min (1-2*b) (min (u-b) (v-b)) := min_le_right _ _
  obtain ⟨db,huv⟩ := le_min_iff.mp hdb
  obtain ⟨du,dv⟩ := le_min_iff.mp huv
  have hud : u-d ∈ Icc b (1-d) := ⟨by linarith, by linarith [hu.2]⟩
  have hvd : v-d ∈ Icc b (1-d) := ⟨by linarith, by linarith [hv.2]⟩
  have hne : (Icc b (1-d)).Nonempty := ⟨v-d, hvd⟩
  have T : ContinuousOn (fun q ↦ h (q+d) - h q) (Icc b (1-d)) := by
    refine (p.cont.comp (continuous_id.add continuous_const).continuousOn ?_).sub
      (p.cont.mono (Icc_subset_Icc_right (by linarith : 1-d ≤ 1)))
    intro q hq
    change q+d ∈ Icc b 1
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨s, hs, hM⟩ := isCompact_Icc.exists_isMaxOn hne T
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn hne T
  refine ⟨d,k,s,t,hd,db,hk,hs,ht,le_trans ?_ (hM hud),le_trans (hm hvd) ?_,?_,?_⟩
  · have H : h (u-d) - k*(u-d) ≤ h u - k*u := hmax ⟨hud.1,by linarith [hu.2]⟩
    simp only [sub_add_cancel]
    linarith only [H]
  · have H : h v + k*v ≤ h (v-d) + k*(v-d) := hmin ⟨hvd.1,by linarith [hv.2]⟩
    simp only [sub_add_cancel]
    linarith only [H]
  · intro z hz
    have hz' : z ∈ Icc b 1 := ⟨hz.1, by linarith [hz.2, p.start_pos]⟩
    have hdδ : d ≤ δ/2 := hδ'
    have g := he hz' (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
                         linarith [hz.2])
    rw [Real.dist_eq, p.boundary, sub_zero] at g
    exact g.le
  · intro z hz
    have hq : z-d ∈ Icc b (1-d) := ⟨by linarith [hz.1], by linarith [hz.2, p.start_pos]⟩
    simpa only [mem_ofPred_eq, sub_add_cancel] using And.intro (hm hq) (hM hq)


private theorem pair {m M u A B : ℝ} (hm : m < 0) (hM : 0 < M)
    (hu : m ≤ u ∧ u ≤ M) (hA : 0 ≤ A ∧ A ≤ 1.75) (hB : 0 ≤ B ∧ B ≤ 1.75) :
    u*A/M + u*B/m ≤ 1.75 := by
  rcases le_total 0 u with e | e
  · have l : u*A/M ≤ A :=
      (div_le_iff₀ hM).2 ((mul_le_mul_of_nonneg_right hu.2 hA.1).trans_eq (mul_comm M A))
    linarith only [l,hA.2,div_nonpos_of_nonneg_of_nonpos (mul_nonneg e hB.1) hm.le]
  · have r : u*B/m ≤ B :=
      (div_le_iff_of_neg hm).2 ((mul_comm B m).trans_le (mul_le_mul_of_nonneg_right hu.1 hB.1))
    linarith only [r,hB.2,div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg e hA.1) hM.le]

private theorem strip {u v X k d : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hu : |u| ≤ k / 1000) (hv : 0 ≤ v ∧ v ≤ 1.75) (hx : k*d ≤ |X|) :
    u*v/X ≤ 0.002/d := by
  have hX := (mul_pos hk hd).trans_le hx
  refine (le_abs_self _).trans ?_
  rw [abs_div, abs_mul, abs_of_nonneg hv.1, div_le_div_iff₀ hX hd]
  have h := mul_le_mul hu hv.2 hv.1 (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h hd.le,hx,mul_pos hk hd]

/-- The window forces a signed solution of the first equation to be nonnegative.
Only the range of the weights at and to the right of twice the boundary matters. -/
theorem nonneg (p : Candidate a b h) (y : ℝ) : 0 ≤ h y := by
  by_contra! neg
  have hy : y ∈ Icc b 1 := by_contra fun e ↦ neg.ne (p.off y e)
  obtain ⟨d,k,s,t,hd,db,hk,hs,ht,hM,hm,hsmall,hbulk⟩ := p.short hy neg
  have hp := (mul_pos hk hd).trans_le hM
  have hn := hm.trans_lt (neg_neg_of_pos (mul_pos hk hd))
  let P (q z : ℝ) := (h z - h (z-d)) * h (z+q) / (h (q+d) - h q)
  have hi (q : ℝ) : IntegrableOn (P q) (Icc b (1-b)) := by
    have H : Integrable (fun z ↦ (h z - h (z-d)) * h (z+q)) := by
      simpa only [sub_zero, Pi.sub_apply, sub_mul] using (p.product 0 q).sub' (p.product d q)
    exact (H.div_const _).integrableOn
  have eq (q : ℝ) (hq : q ∈ Icc b (1-d)) (he : h (q+d) - h q ≠ 0) :
      (∫ z in Icc b (1-b), P q z) = a := by
    unfold P
    rw [integral_div, ← p.increment hd.le hq, mul_div_cancel_right₀ _ he]
  let S := Icc b (1-b)
  let T := Icc b (b+d)
  let E := T.indicator (fun _ ↦ (0.004:ℝ)/d)
  have ht' : MeasurableSet T := measurableSet_Icc
  have ie : IntegrableOn E S :=
    (integrableOn_const (μ := volume) (s := S) (C := (0.004:ℝ)/d)
        isCompact_Icc.measure_ne_top).indicator ht'
  have bound : (∫ z in S, P s z + P t z) ≤ ∫ z in S, (1.75:ℝ) + E z := by
    refine setIntegral_mono_on ((hi s).add (hi t))
      ((integrableOn_const isCompact_Icc.measure_ne_top).add ie) measurableSet_Icc ?_
    intro z hz
    have A := p.late (by linarith [hz.1,hs.1] : 2*b ≤ z+s)
    have B := p.late (by linarith [hz.1,ht.1] : 2*b ≤ z+t)
    by_cases hz' : z < b+d
    · have hT : z ∈ T := ⟨hz.1,hz'.le⟩
      have u : |h z - h (z-d)| ≤ k / 1000 := by
        rw [p.off (z-d) (fun he ↦ by linarith [he.1]), sub_zero]
        exact hsmall _ hT
      have l : P s z ≤ 0.002/d := strip hd hk u A (by rw [abs_of_pos hp]; exact hM)
      have r : P t z ≤ 0.002/d := strip hd hk u B (by rw [abs_of_neg hn]; linarith only [hm])
      unfold E
      rw [indicator_of_mem hT]
      refine (add_le_add l r).trans ?_
      rw [← add_div, show (0.002:ℝ) + 0.002 = 0.004 by norm_num]
      exact le_add_of_nonneg_left (by norm_num)
    · have e : 0 ≤ E z := indicator_nonneg (fun _ _ ↦ by positivity) z
      exact (pair hn hp (hbulk z ⟨le_of_not_gt hz',hz.2⟩) A B).trans (le_add_of_nonneg_right e)
  have sub : T ⊆ S := Icc_subset_Icc_right (by linarith)
  have cut : (∫ z in S, E z) = 0.004 := by
    unfold E
    rw [setIntegral_indicator ht', inter_eq_self_of_subset_right sub, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, add_sub_cancel_left]
    field_simp
  rw [integral_add (hi s) (hi t), eq s hs hp.ne', eq t ht hn.ne,
    integral_add (integrableOn_const isCompact_Icc.measure_ne_top) ie, cut,
    setIntegral_const, Real.volume_real_Icc_of_le (by linarith [p.half]), smul_eq_mul] at bound
  linarith only [bound,(axis_bounds p.start).1,(abs_le.mp p.atom).1]

theorem profile (p : Candidate a b h) : Profile a b h :=
  ⟨p.atom_pos, p.start_pos, p.half, p.cont, p.off, p.nonneg, p.boundary, p.eqn⟩

theorem monotone (p : Candidate a b h) : MonotoneOn h (Iic 1) :=
  p.profile.monotone (Profile.window p.atom (axis_bounds p.start).1)

end Candidate
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Candidate.profile
#print axioms Ruler170.Stationary.Candidate.monotone
