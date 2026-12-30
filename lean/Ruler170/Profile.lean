module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

/-!
# Monotonicity from the free-boundary equation

No smoothness of the density is needed. A single forward step with both signs
would contradict the length of the interval supporting each of two integrals.
The choice of this step takes account of the moving lower limit.
-/
@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170

/-- Autocorrelation of a density, extended by zero before integration. -/
def phi (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, h x * h (x+t)

/-- The first integral equation, with its boundary conditions.
There is no dual function or variational hypothesis here. -/
structure Profile (a b : ℝ) (h : ℝ → ℝ) : Prop where
  atom : 0 < a
  start : 0 < b
  half : b < 1 / 2
  cont : ContinuousOn h (Icc b 1)
  off : ∀ x, x ∉ Icc b 1 → h x = 0
  nonneg : ∀ x, 0 ≤ h x
  boundary : h b = 0
  eqn : ∀ t ∈ Icc b 1, a * h t + phi h t = 1

namespace Profile
variable {a b : ℝ} {h : ℝ → ℝ}

theorem measurable (p : Profile a b h) : Measurable h := by
  classical
  have e : (Icc b 1).piecewise h (fun _ ↦ (0:ℝ)) = h := by
    ext x
    by_cases hx : x ∈ Icc b 1
    · simp [hx]
    · simp [hx, p.off x hx]
  exact e ▸ p.cont.measurable_piecewise continuousOn_const measurableSet_Icc

theorem integrable (p : Profile a b h) : Integrable h := by
  have hs : Function.support h ⊆ Icc b 1 :=
    fun x hx ↦ by_contra fun e ↦ hx (p.off x e)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (p.cont.integrableOn_compact isCompact_Icc)

theorem bound (p : Profile a b h) (x : ℝ) : h x ≤ 1 / a := by
  by_cases hx : x ∈ Icc b 1
  · have key : 0 ≤ phi h x := integral_nonneg fun z ↦ mul_nonneg (p.nonneg z) (p.nonneg _)
    rw [le_div_iff₀ p.atom]
    linarith [p.eqn x hx]
  rw [p.off x hx]
  exact div_nonneg zero_le_one p.atom.le

theorem prod_integrable (p : Profile a b h) (d t : ℝ) :
    Integrable (fun z ↦ h (z-d) * h (z+t)) := by
  refine (p.integrable.comp_add_right t).bdd_mul
    (c := 1/a) (p.integrable.comp_sub_right d).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (p.nonneg _)]
    exact p.bound _

private theorem inc_integrable (p : Profile a b h) (d t : ℝ) :
    Integrable (fun z ↦ (h z - h (z-d)) * h (z+t)) := by
  simpa only [sub_zero, Pi.sub_apply, sub_mul] using
    (p.prod_integrable 0 t).sub' (p.prod_integrable d t)

private theorem shift (h : ℝ → ℝ) (d t : ℝ) :
    phi h (t+d) = ∫ z, h (z-d) * h (z+t) := by
  unfold phi
  rw [← integral_sub_right_eq_self (fun x ↦ h x * h (x + (t+d))) d]
  congr 1
  ext x
  rw [show x - d + (t+d) = x+t by ring]

/-- Difference of two copies of the profile equation. -/
theorem increment (p : Profile a b h) {d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Icc b (1-d)) :
    a * (h (t+d) - h t) = ∫ z in Icc b (1-b), (h z - h (z-d)) * h (z+t) := by
  have he := p.eqn t ⟨ht.1, by linarith [ht.2]⟩
  have he' := p.eqn (t+d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [shift h d t] at he'
  have hi : Integrable (fun z ↦ h z * h (z+t)) := by simpa using p.prod_integrable 0 t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [sub_mul]
    rw [integral_sub hi (p.prod_integrable d t)]
    unfold phi at he
    linarith only [he, he']
  · intro z hz
    by_cases hz' : z < b
    · rw [p.off z (fun h₀ ↦ hz'.not_ge h₀.1),
          p.off (z-d) (fun h₀ ↦ by linarith [h₀.1]), sub_zero, zero_mul]
    have h₁ : 1-b < z := lt_of_not_ge fun h₀ ↦ hz ⟨le_of_not_gt hz', h₀⟩
    rw [p.off (z+t) (fun h₀ ↦ by linarith [h₀.2, ht.1]), mul_zero]

/-- One step small enough to see both signs, chosen to end at a running
maximum near the boundary. The maximum can be zero on a whole initial piece. -/
private theorem step (p : Profile a b h) {δ : ℝ} (hp : 0 < δ) (hδ : b+δ ≤ 1) :
    ∃ d ∈ Ioc 0 δ, ∀ z ∈ Icc b (b+d), h z ≤ h (b+d) := by
  have hs : Icc b (b+δ) ⊆ Icc b 1 := Icc_subset_Icc_right hδ
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : b ≤ b+δ)) (p.cont.mono hs)
  rcases hz.1.eq_or_lt with he | he
  · refine ⟨δ, ⟨hp, le_rfl⟩, fun x hx ↦ le_trans (hmax hx) ?_⟩
    rw [← he, p.boundary]
    exact p.nonneg _
  · refine ⟨z-b, ⟨by linarith, by linarith [hz.2]⟩, ?_⟩
    rw [add_sub_cancel]
    exact fun x hx ↦ hmax ⟨hx.1, hx.2.trans hz.2⟩

private theorem two_signs (p : Profile a b h) {x y : ℝ} (hx : b ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (drop : h y < h x) :
    ∃ d s t : ℝ, 0 < d ∧ s ∈ Icc b (1-d) ∧ t ∈ Icc b (1-d) ∧
      0 < h (s+d) - h s ∧ h (t+d) - h t < 0 ∧
      ∀ z ∈ Icc b (1-b), h (t+d) - h t ≤ h z - h (z-d) ∧
        h z - h (z-d) ≤ h (s+d) - h s := by
  let S := Icc b y ∩ h ⁻¹' Ici (h x)
  have hc : IsCompact S := (p.cont.mono (Icc_subset_Icc_right hy)).upperSemicontinuousOn
    |>.isCompact_inter_preimage_Ici isCompact_Icc (h x)
  have hn : S.Nonempty := ⟨x, ⟨hx, hxy⟩, le_rfl⟩
  obtain ⟨u, hu, hl⟩ := hc.exists_isLeast hn
  obtain ⟨v, hv, hr⟩ := hc.exists_isGreatest hn
  have hb : b < u := lt_of_le_of_ne hu.1.1 fun e ↦ by
    have hu' : h x ≤ h u := hu.2
    rw [← e, p.boundary] at hu'
    exact (p.nonneg y).not_gt (drop.trans_le hu')
  have hvy : v < y := lt_of_le_of_ne hv.1.2 fun e ↦ by
    have hv' : h x ≤ h v := hv.2
    rw [e] at hv'
    exact drop.not_ge hv'
  have hu₁ := hu.1.2.trans hy
  obtain ⟨d, ⟨hd, hd'⟩, record⟩ := p.step (lt_min (sub_pos.mpr hb) (sub_pos.mpr hvy))
    (by linarith [min_le_left (u-b) (y-v)])
  obtain ⟨du, dv⟩ := le_min_iff.mp hd'
  have l : h (u-d) < h x := by
    refine lt_of_not_ge fun h₀ ↦ ?_
    have he := hl (show u-d ∈ S from ⟨⟨by linarith, by linarith [hu.1.2]⟩, h₀⟩)
    linarith
  have r : h (v+d) < h x := by
    refine lt_of_not_ge fun h₀ ↦ ?_
    have he := hr (show v+d ∈ S from ⟨⟨by linarith [hv.1.1], by linarith⟩, h₀⟩)
    linarith
  have T : ContinuousOn (fun q ↦ h (q+d) - h q) (Icc b (1-d)) := by
    refine (p.cont.comp (continuous_id.add continuous_const).continuousOn ?_).sub
      (p.cont.mono (Icc_subset_Icc_right (by linarith : 1-d ≤ 1)))
    intro q hq
    change q+d ∈ Icc b 1
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hud : u-d ∈ Icc b (1-d) := ⟨by linarith, by linarith⟩
  have hvd : v ∈ Icc b (1-d) := ⟨hv.1.1, by linarith⟩
  have hne : (Icc b (1-d)).Nonempty := ⟨v, hvd⟩
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn hne T
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne T
  have pos : 0 < h (s+d) - h s := by
    refine lt_of_lt_of_le ?_ (hmax hud)
    simp only [sub_add_cancel]
    exact sub_pos.mpr (l.trans_le hu.2)
  have neg : h (t+d) - h t < 0 := (hmin hvd).trans_lt (sub_neg.mpr (r.trans_le hv.2))
  refine ⟨d, s, t, hd, hs, ht, pos, neg, ?_⟩
  intro z hz
  by_cases hzd : b ≤ z-d
  · have hq : z-d ∈ Icc b (1-d) := ⟨hzd, by linarith [hz.2, p.start]⟩
    simpa only [mem_ofPred_eq, sub_add_cancel] using And.intro (hmin hq) (hmax hq)
  · rw [p.off (z-d) (fun he ↦ hzd he.1), sub_zero]
    refine ⟨neg.le.trans (p.nonneg z), (record z ⟨hz.1, by linarith⟩).trans ?_⟩
    have hb' : b ∈ Icc b (1-d) := ⟨le_rfl, hvd.1.trans hvd.2⟩
    simpa only [mem_ofPred_eq, p.boundary, sub_zero] using hmax hb'

/-- The two normalized increments cannot both contribute positively. -/
private theorem normalized {m M u A B c : ℝ} (hm : m < 0) (hM : 0 < M)
    (hu : m ≤ u ∧ u ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ c) (hb : B ≤ c) :
    u*A/M + u*B/m ≤ c := by
  rcases le_total 0 u with e | e
  · have l : u*A/M ≤ A :=
      (div_le_iff₀ hM).2 ((mul_le_mul_of_nonneg_right hu.2 hA).trans_eq (mul_comm M A))
    have r := div_nonpos_of_nonneg_of_nonpos (mul_nonneg e hB) hm.le
    linarith
  · have l := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg e hA) hM.le
    have r : u*B/m ≤ B :=
      (div_le_iff_of_neg hm).2 ((mul_comm B m).trans_le (mul_le_mul_of_nonneg_right hu.1 hB))
    linarith

/-- A nonnegative continuous solution in the stated width range must be
nondecreasing up to the right endpoint, including its zero extension on the left. -/
theorem monotone (p : Profile a b h) (width : 1-2*b < 2*a^2) :
    MonotoneOn h (Iic 1) := by
  intro x hx y hy hxy
  change y ≤ 1 at hy
  by_cases hxb : b ≤ x
  · by_contra! drop
    obtain ⟨d, s, t, hd, hs, ht, hM, hm, limits⟩ := p.two_signs hxb hxy hy drop
    let P (q z : ℝ) := (h z - h (z-d)) * h (z+q) / (h (q+d) - h q)
    have hi (q : ℝ) : IntegrableOn (P q) (Icc b (1-b)) :=
      ((p.inc_integrable d q).div_const _).integrableOn
    have eq (q : ℝ) (hq : q ∈ Icc b (1-d)) (he : h (q+d) - h q ≠ 0) :
        (∫ z in Icc b (1-b), P q z) = a := by
      unfold P
      rw [integral_div, ← p.increment hd.le hq, mul_div_cancel_right₀ _ he]
    have bound : (∫ z in Icc b (1-b), P s z + P t z) ≤ ∫ _z in Icc b (1-b), 1/a := by
      refine setIntegral_mono_on ((hi s).add (hi t)) (integrableOn_const ?_)
        measurableSet_Icc ?_
      · exact isCompact_Icc.measure_ne_top
      · intro z hz
        exact normalized hm hM (limits z hz) (p.nonneg _) (p.nonneg _) (p.bound _) (p.bound _)
    rw [integral_add (hi s) (hi t), eq s hs hM.ne', eq t ht hm.ne,
      setIntegral_const, Real.volume_real_Icc_of_le (by linarith [p.half]), smul_eq_mul,
      ← mul_div_assoc, mul_one, le_div_iff₀ p.atom] at bound
    linarith
  · rw [p.off x (fun e ↦ hxb e.1)]
    exact p.nonneg _

theorem phi_even (t : ℝ) : phi h (-t) = phi h t := by
  unfold phi
  rw [← integral_add_right_eq_self (fun z ↦ h z * h (z + -t)) t]
  simp only [add_neg_cancel_right, mul_comm]

/-- Comparison on the interval of lags below the free boundary. -/
theorem phi_lower (p : Profile a b h) (width : 1-2*b < 2*a^2) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ b) : 1 ≤ phi h t := by
  have hb := p.eqn b ⟨le_rfl, by linarith [p.half]⟩
  rw [p.boundary, mul_zero, zero_add] at hb
  have e (q : ℝ) : phi h q = ∫ z, h (z-q) * h z := by
    simpa using shift h q 0
  rw [← hb, e b, e t]
  have hi (q : ℝ) : Integrable (fun z ↦ h (z-q) * h z) := by
    simpa using p.prod_integrable q 0
  refine integral_mono (hi b) (hi t) ?_
  intro z
  by_cases hz : z ≤ 1
  · exact mul_le_mul_of_nonneg_right
      (p.monotone width (show z-b ≤ 1 by linarith) (show z-t ≤ 1 by linarith)
        (by linarith)) (p.nonneg z)
  · simp [p.off z (fun he ↦ hz he.2)]

theorem density_lower (p : Profile a b h) (width : 1-2*b < 2*a^2)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    1 ≤ a * h t + a * h (-t) + phi h t := by
  have pos (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) : 1 ≤ a * h s + phi h s := by
    rcases le_total b s with e | e
    · exact (p.eqn s ⟨e, hs'⟩).ge
    · exact (p.phi_lower width hs e).trans (le_add_of_nonneg_left (mul_nonneg p.atom.le (p.nonneg s)))
  rcases le_total 0 t with e | e
  · linarith only [pos t e ht.2, mul_nonneg p.atom.le (p.nonneg (-t))]
  · have hn := pos (-t) (neg_nonneg.mpr e) (by linarith [ht.1])
    rw [phi_even] at hn
    linarith only [hn, mul_nonneg p.atom.le (p.nonneg t)]

/-- The whole published window, including its endpoints, satisfies the width condition. -/
theorem window {a b : ℝ} (ha : |a - 0.6266| ≤ 0.017) (hb : 0.160103 ≤ b) :
    1-2*b < 2*a^2 := by
  have h₀ : 0.6096 ≤ a := by linarith [(abs_le.mp ha).1]
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.6096) h₀ 2]

end Profile
end Ruler170
end
