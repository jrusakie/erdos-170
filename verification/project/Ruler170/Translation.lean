module

public import Ruler170.Assembly

/-!
# From translated profiles to integrated charges

The hypotheses are the scalar enclosures in the translation argument of
Appendix H and the weighted Cauchy inequalities for the couplings.
All comparisons in this file are exact. No numerical files are read.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Ruler170.Translation

def price (x : ℝ) := min ((0.1475+6*x)^2) (0.8825^2)
def lead (x : ℝ) := 3.42*x^2 - 0.03*x - 0.000000001
def start (x law scale jump : ℝ) :=
  lead x - law - scale*(20*x+0.065) - jump
def later (x : ℝ) := lead x - 0.000167 - 0.000035 - 0.000087*(32*x+0.86)
def tails (x : ℝ) :=
  (81/128)*0.000207*(0.2015/(2*(0.16019-x)^2) + 2.36/(8*(0.16019-x)) + 6.95/2)
def central : ℝ :=
  (81/128)*(0.2015*0.41 + 2.36*0.000207/0.08 + 6.95*0.000207/2)
def edge (x : ℝ) :=
  (81/128)*(0.2015 + 2.36*(0.01439+x-0.16019) + 6.95*0.000207)/2

/-- Scalar lower bounds on the five successive intervals. -/
def Enclosure (C x n : ℝ) : Prop :=
  0 < x ∧ x < 0.16020 ∧
  if x < 0.02 then
    (C = 0.00021847 ∧ start x 0.000001 0.000000137 0.000000003 ≤ n) ∨
    (C = 0.00044696 ∧ start x 0.000167 0.000087 0.000002 ≤ n)
  else if x < 0.05 then start x 0.000167 0.000087 0.0001 ≤ n
  else if x < 0.14 then later x - tails x ≤ n
  else if x < 0.15 then later x - central ≤ n
  else later x - edge x ≤ n

theorem nonneg (x : ℝ) : 0 ≤ price x :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem early (x n C : ℝ)
    (h : (C = 0.00021847 ∧ start x 0.000001 0.000000137 0.000000003 ≤ n) ∨
         (C = 0.00044696 ∧ start x 0.000167 0.000087 0.000002 ≤ n)) :
    0.004416*(0.1475+6*x)^2 ≤ n+C := by
  unfold start lead at h
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · nlinarith only [h, sq_nonneg (x - 0.0058)]
  · nlinarith only [h, sq_nonneg (x - 0.0061)]

theorem middle (x : ℝ) (hx : 0.02 ≤ x) :
    0.004416*(0.1475+6*x)^2 ≤ start x 0.000167 0.000087 0.0001 := by
  unfold start lead
  nlinarith only [hx,sq_nonneg (x-0.02)]

/-- Bernstein expansion on the closed interval. Both directions of
the denominator inequality use the strict distance from 0.16019. -/
theorem quartic (x : ℝ) (lo : 0.05 ≤ x) (hi : x ≤ 0.14) :
    0.004416*0.8825^2 ≤ later x - tails x := by
  have H : 0 < 0.16019-x := by linarith only [hi]
  let a := x-0.05
  let b := 0.14-x
  have ha : 0 ≤ a := sub_nonneg.mpr lo
  have hb : 0 ≤ b := sub_nonneg.mpr hi
  have E :
      (later x - 0.004416*0.8825^2)*(0.16019-x)^2 -
        (81/128)*0.000207*(0.2015/2 + 2.36*(0.16019-x)/8 + 6.95*(0.16019-x)^2/2) =
      11241203063783311/46656000000000000*b^4 +
      62270733375934411/11664000000000000*a*b^3 +
      90375108613305511/7776000000000000*a^2*b^2 +
      37949254215896611/11664000000000000*a^3*b +
      6951615623707711/46656000000000000*a^4 := by
    unfold later lead a b
    ring
  have h : 0 ≤ (later x - 0.004416*0.8825^2)*(0.16019-x)^2 -
      (81/128)*0.000207*(0.2015/2 + 2.36*(0.16019-x)/8 + 6.95*(0.16019-x)^2/2) := by
    rw [E]
    positivity
  have ht : tails x * (0.16019-x)^2 =
      (81/128)*0.000207*(0.2015/2 + 2.36*(0.16019-x)/8 + 6.95*(0.16019-x)^2/2) := by
    unfold tails
    field_simp
  rw [←ht] at h
  apply le_of_mul_le_mul_right _ (pow_pos H 2)
  linarith only [h]

theorem final_cells (x : ℝ) :
    (0.14 ≤ x → 0.004416*0.8825^2 ≤ later x - central) ∧
    (0.15 ≤ x → 0.004416*0.8825^2 ≤ later x - edge x) := by
  unfold later lead central edge
  constructor
  · intro hx
    nlinarith only [hx,sq_nonneg (x-0.14)]
  · intro hx
    nlinarith only [hx,sq_nonneg (x-0.15)]

theorem pointwise {x n C γ : ℝ} (h : Enclosure C x n) (hu : γ ≤ 0.004416) :
    γ*price x ≤ n + (Ioo 0 (0.02:ℝ)).indicator (fun _ => C) x := by
  obtain ⟨hp,_,h⟩ := h
  have low := (mul_le_mul_of_nonneg_right hu (nonneg x)).trans
    (mul_le_mul_of_nonneg_left (min_le_left ((0.1475+6*x)^2) (0.8825^2)) (by norm_num))
  have high := (mul_le_mul_of_nonneg_right hu (nonneg x)).trans
    (mul_le_mul_of_nonneg_left (min_le_right ((0.1475+6*x)^2) (0.8825^2)) (by norm_num))
  split_ifs at h with hl hm ht hc
  · rw [indicator_of_mem (show x ∈ Ioo (0:ℝ) 0.02 from ⟨hp,hl⟩)]
    exact low.trans (early x n C h)
  all_goals
    rw [indicator_of_notMem (show x ∉ Ioo (0:ℝ) 0.02 from fun ht => hl ht.2), add_zero]
  · exact low.trans ((middle x (le_of_not_gt hl)).trans h)
  · exact high.trans ((quartic x (le_of_not_gt hm) ht.le).trans h)
  · exact high.trans (((final_cells x).1 (le_of_not_gt ht)).trans h)
  · exact high.trans (((final_cells x).2 (le_of_not_gt hc)).trans h)

/-- Completing a square from the weighted Cauchy bound. -/
theorem square {l P Q : ℝ} (m : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : l^2 ≤ 4*P*Q) : 0 ≤ P + m*l + m^2*Q := by
  rcases hq.eq_or_lt with he|ht
  · have hl : l = 0 := by
      rw [← he,mul_zero] at h
      nlinarith only [h,sq_nonneg l]
    simpa [← he,hl]
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [sq_nonneg (l+2*m*Q),h]

/-- Integrate against the unnormalised cross measure or its overflow.
There is no division by the mass of a possibly empty part. -/
theorem integrate (ν : Measure ℝ) [IsFiniteMeasure ν] {a m P C G : ℝ} (ha : 0 < a)
    (hm : ν.real univ = a*m) (hp : 0 ≤ P)
    {n l Q : ℝ → ℝ} (hint : Integrable (fun t => n t + l t) ν)
    (hval : ∫ t, n t + l t ∂ν ≤ a*G)
    (hcost : ∀ᵐ t ∂ν, 0 ≤ Q t ∧ (l t)^2 ≤ 4*P*Q t ∧
        m*Q t ≤ n t + (Ioo 0 (0.02:ℝ)).indicator (fun _ => C) t) :
    -(ν.real (Ioo 0 0.02))*C ≤ a*(G+P) := by
  by_cases hn : ν = 0
  · subst ν
    rw [integral_zero_measure] at hval
    rw [measureReal_def]
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, neg_zero, zero_mul]
    rw [mul_add]
    exact add_nonneg hval (mul_nonneg ha.le hp)
  let : NeZero ν := ⟨hn⟩
  have hm' : 0 < m := by
    have h : 0 < ν.real univ := measureReal_univ_pos
    rw [hm] at h
    exact pos_of_mul_pos_right h ha.le
  let c := (Ioo 0 (0.02:ℝ)).indicator (fun _ => C)
  have hc : Integrable c ν := (integrable_const _).indicator measurableSet_Ioo
  have ht : 0 ≤ ∫ t, P+m*((n t+l t)+c t) ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hcost] with t H
    change 0 ≤ Q t ∧ (l t)^2 ≤ 4*P*Q t ∧ m*Q t ≤ n t + c t at H
    change 0 ≤ P+m*((n t+l t)+c t)
    linarith only [square m hp H.1 H.2.1, mul_le_mul_of_nonneg_left H.2.2 hm'.le]
  have e : (∫ t, c t ∂ν) = ν.real (Ioo 0 0.02)*C :=
    integral_indicator_const C measurableSet_Ioo
  have hsum : Integrable (fun t => (n t+l t)+c t) ν := hint.add hc
  rw [integral_add (integrable_const P) (hsum.const_mul m),
    integral_const, smul_eq_mul, integral_const_mul, integral_add hint hc, e, hm] at ht
  apply le_of_mul_le_mul_left _ hm'
  linarith only [ht,mul_le_mul_of_nonneg_left hval hm'.le]

/-- The gap interaction after subtracting the term in the unprojected
norm. The measure here has mass a times the gap mass. -/
def GapData (ν : Measure ℝ) (a v C P G : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ C ∧ ν.real (Ioo 0 0.02) / a ≤ 5.70*v ∧
  ∃ n l : ℝ → ℝ, Integrable (fun t => n t + l t) ν ∧
    (∫ t, n t + l t ∂ν) ≤ a*G ∧
    ∀ᵐ t ∂ν, Enclosure C t (n t) ∧ (l t)^2 ≤ 4*P*price t

theorem gap {ν : Measure ℝ} [IsFiniteMeasure ν] {a m v C P G : ℝ}
    (ha : 0 < a) (hm : ν.real univ = a*m) (hu : m ≤ 0.004416)
    (data : GapData ν a v C P G) :
    -5.70*C*v ≤ G+P := by
  obtain ⟨hp,hc,small,n,l,hint,hval,he⟩ := data
  have h := integrate ν (C := C) (Q := price) ha hm hp hint hval (by
    filter_upwards [he] with t H
    exact ⟨nonneg t,H.2,pointwise H.1 hu⟩)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp small) hc]

/-- The corresponding data for the already paid excess part. -/
def ExcessData (ν : Measure ℝ) (a P E : ℝ) : Prop :=
  0 ≤ P ∧ ν.real univ / a ≤ 0.00059053 ∧
  ∃ n l : ℝ → ℝ, Integrable (fun t => n t + l t) ν ∧
    (∫ t, n t + l t ∂ν) ≤ a*E ∧
    ∀ᵐ t ∂ν, 0.058 ≤ n t ∧ (l t)^2 ≤ 4*P*(1.08*(4.5+3.6))^2

theorem excess {ν : Measure ℝ} [IsFiniteMeasure ν] {a P E : ℝ}
    (ha : 0 < a) (data : ExcessData ν a P E) :
    0 ≤ E+P := by
  obtain ⟨hp,hu,n,l,hint,hval,he⟩ := data
  have hm : ν.real univ = a*(ν.real univ/a) := (mul_div_cancel₀ _ ha.ne').symm
  have h := integrate ν (C := 0) (Q := fun _ => (1.08*(4.5+3.6))^2)
      ha hm hp hint hval (by
        filter_upwards [he] with t H
        refine ⟨sq_nonneg _, H.2, ?_⟩
        have iv : (Ioo 0 (0.02:ℝ)).indicator (fun _ => (0:ℝ)) t = 0 := by
          by_cases h : t ∈ Ioo (0:ℝ) 0.02
          · exact indicator_of_mem h _
          · exact indicator_of_notMem h _
        rw [iv,add_zero]
        linarith only [hu,H.1])
  rw [mul_zero] at h
  exact nonneg_of_mul_nonneg_right h ha

end Ruler170.Translation
end
