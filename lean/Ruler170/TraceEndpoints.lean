module

public import Ruler170.TraceEndpointBounds
public import Ruler170.LowProgram

/-!
# Pointwise bounds and reduction of the static model

There is no sign condition on the response. A one-sided bound on the
short initial interval suffices. Outside the unit interval we allow a
larger response. The same test is used in the recipe and in both endpoints.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel

structure ResponseBounds (b : ℝ) (Y : Test) : Prop where
  left : ∀ t, t < b → Y.val t = 0
  early : ∀ t ∈ Icc b 0.27, Y.val t ≤ 3.7
  size : ∀ t ∈ Icc b 1, |Y.val t| ≤ 7
  tail : ∀ t ∈ Icc 1 1.2, |Y.val t| ≤ 9

theorem r_bound {r : ℝ} (e : r ∈ Icc (-0.0048) 0.0089) : |r| ≤ 0.009 := by
  rw [abs_le]
  constructor <;> linarith only [e.1,e.2]

theorem ResponseBounds.interior {b r : ℝ} {Y : Test} (u : ResponseBounds b Y)
    (e : r ∈ Icc (-0.0048) 0.0089) {t : ℝ} (ht : t ∈ Icc b 1) :
    r*Y.val t ≤ 0.063 := by
  have E := mul_le_mul (r_bound e) (u.size t ht) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E
  exact (le_abs_self _).trans (E.trans (by norm_num))

theorem ResponseBounds.first {b r : ℝ} {Y : Test} (u : ResponseBounds b Y)
    (e : r ∈ Icc (-0.0048) 0.0089) {t : ℝ} (ht : t ∈ Icc b 0.27) :
    r*Y.val t ≤ 0.0336 := by
  rcases le_total 0 r with l|l
  · exact (mul_le_mul_of_nonneg_left (u.early t ht) l).trans (by linarith only [e.2])
  have W := (abs_le.mp (u.size t ⟨ht.1,ht.2.trans (by norm_num)⟩)).1
  exact (mul_le_mul_of_nonpos_left W l).trans (by linarith only [e.1])

theorem price_bound {t b E x D : ℝ} (u : exp (4*(t-b)) ≤ E) (d : x ≤ D) (p : 0 ≤ D) :
    1.3 * (Borel.weight b t * x) ≤ 0.0715*E*D := by
  unfold Borel.weight
  calc
    _ ≤ 1.3 * (0.055 * exp (4*(t-b)) * D) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by positivity)) (by norm_num)
    _ ≤ 1.3 * (0.055 * E * D) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left u (by norm_num)) p) (by norm_num)
    _ = _ := by ring

end Ruler170.Wirtinger.Trace

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Wirtinger.Trace Ruler170.Borel Ruler170.Shares

variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)
    (P : Variation a b h p) {Y : Test} (u : ResponseBounds b Y)
    {r : ℝ} (e : r ∈ Icc (-0.0048) 0.0089)
include S u e

theorem test_nonneg (t : ℝ) (ht : t ∈ Icc b 1.2) : 0 ≤ S.extension.val t - r*Y.val t := by
  have H := S.extension_floor t ht
  rcases le_total t 1 with q|q
  · linarith only [H,u.interior e ⟨ht.1,q⟩]
  have E := mul_le_mul (r_bound e) (u.tail t ⟨q,ht.2⟩) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at E
  linarith only [H,(abs_le.mp E).2]

include P
theorem test_price (t : ℝ) (ht : t ∈ Icc b 1) :
    1.3 * (Borel.weight b t * (1/0.6219 - (h t+r*p t))) ≤ S.extension.val t - r*Y.val t := by
  have M := mul_le_mul (r_bound e) (S.p_top P t) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at M
  have D : 1/0.6219 - (h t+r*p t) ≤ 1.657 - h t := by linarith only [(abs_le.mp M).1]
  have N : 0.16 ≤ b := (axis_bounds S.1.start).1.trans' (by norm_num)
  have D₀ := D.trans (sub_le_self _ (S.1.nonneg t))
  rcases le_total t 0.27 with j|j
  · have H := exp_early (sub_nonneg.mpr ht.1) (by linarith only [j,N])
    apply (price_bound H D₀ (by norm_num)).trans
    linarith only [u.first e ⟨ht.1,j⟩,S.extension_early ⟨ht.1,j⟩,j,N]
  have V := u.interior e ht
  rcases le_total t 0.41 with k|k
  · have H := (exp_le_exp.mpr (show 4*(t-b) ≤ 1 by linarith only [k,N])).trans exp_unit
    apply (price_bound H D₀ (by norm_num)).trans
    linarith only [V,S.extension_middle ⟨j,k⟩]
  have W := S.extension_late ⟨k,ht.2⟩
  rcases le_total t 0.66 with l|l
  · have H : exp (4*(t-b)) ≤ 9 := by
      apply (exp_le_exp.mpr (show 4*(t-b) ≤ 2 by linarith only [l,N])).trans
      rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 2).trans (by norm_num)
    apply (price_bound H (D.trans (show 1.657 - h t ≤ 0.857 by
      linarith only [S.h_late ⟨k,ht.2⟩])) (by norm_num)).trans
    linarith only [V,W]
  have H := (exp_le_exp.mpr (show 4*(t-b) ≤ 3.36 by linarith only [ht.2,N])).trans exp_end
  apply (price_bound H (D.trans (show 1.657 - h t ≤ 0.217 by
    linarith only [S.h_end ⟨l,ht.2⟩])) (by norm_num)).trans
  linarith only [V,W]

theorem test_endpoint (A : Plan) (X : Axes) :
    (Source.mk A X S.extension Y).endpoint b h p r :=
  ⟨S.test_nonneg u e,S.test_price P u e⟩

omit e in
theorem static_of_fit (A : Plan) (X : Axes)
    (fit : A.Precision ((Source.mk A X S.extension Y).atRecipe a b h p)) :
    (Source.mk A X S.extension Y).Static a b h p :=
  ⟨fit,S.residual_tests P,S.extension_even,S.extension_left,u.left,
    S.test_endpoint P u (by norm_num) A X,S.test_endpoint P u (by norm_num) A X,
    S.extension_order,S.extension_recurrence⟩

omit e in
theorem fixedModel_of_fit (A : Plan) (X : Axes)
    (fit : A.Precision ((Source.mk A X S.extension Y).atRecipe a b h p)) :
    (Source.mk A X S.extension Y).FixedModel :=
  (Source.fixedModel_iff _).mpr ⟨a,b,h,w,p,S,P,S.static_of_fit P u A X fit⟩

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @test_endpoint
#check @fixedModel_of_fit
#print axioms test_endpoint
#print axioms static_of_fit
#print axioms fixedModel_of_fit
