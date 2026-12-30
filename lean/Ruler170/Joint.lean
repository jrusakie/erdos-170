module

public import Ruler170.Intervals

/-!
# From a single leaf of linear estimates to D1 through D10

Chebyshev's bound about the prescribed centre suffices for *both* windows
in the gap estimate. This avoids any choice between two nearly equal bounds.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization
open Windows SparseRulers Reduction Ruler170.Dual

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {L : Leaf}

private theorem fraction {r l t u : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (hl : r ≤ l) (hu : t ≤ u) : r / u ≤ l / t :=
  (div_le_div_of_nonneg_left hr ht hu).trans (div_le_div_of_nonneg_right hl ht.le)

private theorem prob (ha : 0 < initial μ) {t x : ℝ}
    (h : μ.real (Icc t 0.16) ≤ initial μ*x) : probability μ t ≤ x := by
  rw [probability,div_le_iff₀ ha,mul_comm]
  exact (count_le μ le_rfl).trans h

theorem joint_price (H : L.Holds μ) (ha : 0 < L.low) (hc : L.pos < 0.18-edge) :
    extra μ ≤ L.cost := by
  have P {x : ℝ} (hx : 0.18 ≤ x) : probability μ (x-edge) ≤ L.price x := by
    have d := sub_le_sub_right hx edge
    refine (tail (ha.trans_le H.low) (hc.trans_le d)).trans ?_
    exact div_le_div_of_nonneg_right
      (fraction (second_nonneg μ _) ha H.sq H.low) (sq_nonneg _)
  have D : μ.real (Ioc 0.18 0.20) ≤ L.delta :=
    drift μ (by norm_num) (by norm_num) (by norm_num [c₁,c₂]) H.top H.l18 H.u20
  have E : μ.real (Ioc 0.20 0.22) ≤ L.eps :=
    drift μ (by norm_num) (by norm_num) (by norm_num [c₂,c₃]) H.top H.l20 H.u22
  have nn (t : ℝ) : 0 ≤ probability μ t :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  exact add_le_add (mul_le_mul (P le_rfl) D measureReal_nonneg ((nn _).trans (P le_rfl)))
    (mul_le_mul (P (by norm_num)) E measureReal_nonneg ((nn _).trans (P (by norm_num))))

theorem from_leaf (hf : Feasible μ)
    (al : 0.62660077360 ≤ a) (au : a ≤ 0.62660077362) (bl : 0.16 ≤ b) (bu : b ≤ edge)
    (hc : Common μ) (hv : L.Valid) (H : L.Holds μ) : Data a b μ := by
  obtain ⟨hl,hd,hv,hm,hg,ht,hs,hh⟩ := hv
  have ha : 0 < L.low := by linarith only [hl]
  have hi := ha.trans_le H.low
  have mean : centre μ ≤ L.fst/L.low := by
    apply fraction _ ha H.fst H.low
    refine integral_nonneg_of_ae ?_
    exact (ae_restrict_mem measurableSet_Ico).mono fun _ h ↦ h.1
  have start := hl.trans H.low
  obtain ⟨G,T⟩ := joint hi bu
  have extra_cost := joint_price H ha hd
  obtain ⟨ex,et⟩ := payment hf bl
  refine ⟨hc,by linarith only [start],by linarith only [hc.upper],
    by linarith only [start,au],by linarith only [hc.upper,al],?_,mean.trans hm,
    prob hi hc.w15,prob hi hc.w20,prob hi hc.w25,prob hi hc.w30,prob hi hc.w35,prob hi hc.w40,
    ?_,G.trans ((add_le_add H.g18 extra_cost).trans hg),?_,?_,?_,?_,?_⟩
  · exact (variance_le hi L.pos).trans ((fraction (second_nonneg μ _) ha H.sq H.low).trans hv)
  · rw [gap_eq]
    exact div_nonneg measureReal_nonneg hi.le
  · have c := mul_le_mul_of_nonneg_left H.top (show 0 ≤ c₁ by norm_num [c₁])
    linarith only [ht,c,H.u18,T,extra_cost]
  · rw [excessMass, div_le_iff₀ hi]
    linarith only [ex,H.e16,H.low]
  · rw [div_le_iff₀ hi]
    linarith only [et,H.e20,H.low]
  · have m : L.fst/L.low < 0.03 := by linarith only [hm]
    have n := mean.trans_lt m
    have u := fraction (show 0 ≤ μ.real (Icc 0.05 0.16) from measureReal_nonneg)
      (sq_pos_of_pos (sub_pos.mpr m)) H.g16
      (pow_le_pow_left₀ (sub_nonneg.mpr m.le) (sub_le_sub_left mean (0.03:ℝ)) 2)
    rw [mul_comm]
    exact (pay_small hi n).trans (mul_le_mul_of_nonneg_left (u.trans hs) (variance_nonneg μ))
  refine (div_le_div_of_nonneg_right (small μ) hi.le).trans ?_
  have l := (count_le μ le_rfl).trans H.f30
  exact (fraction (mul_nonneg measureReal_nonneg measureReal_nonneg) ha
    (mul_le_mul l H.g16 measureReal_nonneg (measureReal_nonneg.trans l)) H.low).trans hh

end Ruler170.Localization
#print axioms Ruler170.Localization.from_leaf
