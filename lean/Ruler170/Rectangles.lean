module

public import Ruler170.Windows

/-!
# The correlated estimate for the gap

The two increments use half-open intervals on the right, so atoms at the
breaks are counted once. Only the support of the two factors is used.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section

namespace Ruler170.Windows
open SparseRulers Reduction Ruler170.Dual

def edge : ℝ := 0.1601971606
def extra (μ : Measure ℝ) :=
  probability μ (0.18-edge) * μ.real (Ioc 0.18 0.20) +
  probability μ (0.20-edge) * μ.real (Ioc 0.20 0.22)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ}

theorem back_le (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ) :
    (back μ).real S ≤ μ.real S :=
  ENNReal.toReal_mono (measure_ne_top μ S) (Measure.restrict_le_self S)

theorem rectangles (hb : b ≤ edge) :
    (cross μ).real (Ioo 0 b) ≤ initial μ * μ.real (Icc 0.05 0.18) +
      (count μ (0.18-edge)*μ.real (Ioc 0.18 0.20) +
       count μ (0.20-edge)*μ.real (Ioc 0.20 0.22)) := by
  let A := (univ : Set ℝ) ×ˢ Icc (0.05:ℝ) 0.18
  let T := Ici (0.18-edge) ×ˢ Ioc (0.18:ℝ) 0.20
  let U := Ici (0.20-edge) ×ˢ Ioc (0.20:ℝ) 0.22
  refine (cover (T := A ∪ (T ∪ U)) measurableSet_Ioo ?_).trans ?_
  · intro x hx y hy d
    rcases le_or_gt y 0.18 with l|l
    · exact Or.inl ⟨mem_univ _,by linarith [hy.1],l⟩
    right
    rcases le_or_gt y 0.20 with k|k
    · exact Or.inl ⟨show 0.18-edge ≤ x by linarith [d.2],l,k⟩
    exact Or.inr ⟨show 0.20-edge ≤ x by linarith [d.2],k,
      by linarith [hx.2,d.2,show edge < 0.17 by norm_num [edge]]⟩
  refine (measureReal_union_le A _).trans (add_le_add ?_ ((measureReal_union_le T U).trans
    (add_le_add ?_ ?_)))
  · unfold A
    rw [measureReal_prod_prod,front_mass]
    exact mul_le_mul_of_nonneg_left (back_le _ _) measureReal_nonneg
  · unfold T
    rw [measureReal_prod_prod]
    exact mul_le_mul_of_nonneg_left (back_le _ _) measureReal_nonneg
  · unfold U
    rw [measureReal_prod_prod]
    exact mul_le_mul_of_nonneg_left (back_le _ _) measureReal_nonneg

theorem joint (ha : 0 < initial μ) (hb : b ≤ edge) :
    gap μ b ≤ μ.real (Icc 0.05 0.18) + extra μ ∧
    initial μ + gap μ b ≤ μ.real (Icc 0 0.18) + extra μ := by
  have g : gap μ b ≤ μ.real (Icc 0.05 0.18) + extra μ := by
    rw [gap_eq]
    refine (div_le_div_of_nonneg_right (rectangles hb) ha.le).trans_eq ?_
    unfold extra probability
    field_simp
  have dj : Disjoint (Ico (0:ℝ) (1/20)) (Icc (1/20) 0.18) :=
    disjoint_left.mpr fun _ l r ↦ l.2.not_ge r.1
  have m := measureReal_union (μ := μ) dj measurableSet_Icc
  rw [Ico_union_Icc_eq_Icc (by norm_num) (by norm_num), show (1:ℝ)/20 = 0.05 by norm_num] at m
  rw [m, show μ.real (Ico 0 0.05) = initial μ by norm_num [initial],add_assoc]
  exact ⟨g,add_le_add le_rfl g⟩

theorem drift (μ : Measure ℝ) [IsFiniteMeasure μ] {x y c d u v l : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hcd : c ≤ d)
    (hu : μ.real (Icc 0 0.16) ≤ u)
    (hl : l ≤ μ.real (Icc 0 x) - c*μ.real (Icc 0 0.16))
    (hv : μ.real (Icc 0 y) - d*μ.real (Icc 0 0.16) ≤ v) :
    μ.real (Ioc x y) ≤ (d-c)*u + v - l := by
  have dj : Disjoint (Icc 0 x) (Ioc x y) :=
    disjoint_left.mpr fun _ L R ↦ R.1.not_ge L.2
  have m := measureReal_union (μ := μ) dj measurableSet_Ioc
  rw [Icc_union_Ioc_eq_Icc hx hxy] at m
  linarith only [m,hl,hv,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hcd)]

def waste (μ : Measure ℝ) (t : ℝ) := 2*(slack μ).real (Icc t 1)

theorem payment (hf : Feasible μ) (hb : 0.16 ≤ b) :
    2*(overflow μ b).real univ ≤ waste μ 0.16 ∧
    2*(overflow μ b).real (Icc 0.2 1) ≤ waste μ 0.2 := by
  have h := overflow_le hf (show 0 < b by linarith)
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (h univ)).trans ?_
    rw [← measureReal_def,measureReal_restrict_apply_univ]
    exact measureReal_mono (Icc_subset_Icc hb le_rfl)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h.trans Measure.restrict_le_self _)

end Ruler170.Windows
#print axioms Ruler170.Windows.joint
#print axioms Ruler170.Windows.payment
