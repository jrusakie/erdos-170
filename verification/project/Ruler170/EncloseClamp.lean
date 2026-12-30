module

public import Ruler170.EncloseBounds

/-!
# The comparison curve extended constantly at both ends
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

theorem increments {F D : ℝ → ℝ} (h : ∀ t, HasDerivAt F (D t) t)
    {x y : ℝ} (p : x ≤ y) :
    ∃ t ∈ Icc x y, F y - F x = D t * (y-x) := by
  rcases p.eq_or_lt with rfl|e
  · exact ⟨x,⟨le_rfl,le_rfl⟩,by simp⟩
  have C : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
  obtain ⟨t,tv,ft⟩ := exists_hasDerivAt_eq_slope F D e C.continuousOn (fun z _ ↦ h z)
  exact ⟨t,Ioo_subset_Icc_self tv,((eq_div_iff (sub_pos.mpr e).ne').mp ft).symm⟩

theorem falling : AntitoneOn P₁ (Icc (2*b₀) top) := by
  intro x a y b p
  obtain ⟨t,tv,e⟩ := increments P₁_D p
  exact sub_nonpos.mp (e.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (downward t ⟨a.1.trans tv.1,tv.2.trans b.2⟩) (sub_nonneg.mpr p)))

theorem nonneg_slope (x : ℝ) (p : x ∈ Icc b₀ top) : 0 ≤ P₁ x := by
  rcases le_total x (2*b₀) with h|h
  · exact before_turn x ⟨p.1,h⟩
  rw [← p_right]
  exact falling ⟨h,p.2⟩ ⟨b_hi.le,le_rfl⟩ p.2

theorem rising : MonotoneOn poly (Icc b₀ top) := by
  intro x a y b p
  obtain ⟨t,tv,e⟩ := increments poly_D p
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg
    (nonneg_slope t ⟨a.1.trans tv.1,tv.2.trans b.2⟩) (sub_nonneg.mpr p) :
    0 ≤ poly y - poly x)

def trim (x : ℝ) := min top (max b₀ x)
def g (x : ℝ) := poly (trim x)
theorem inside (x : ℝ) : trim x ∈ Icc b₀ top :=
  ⟨le_min b_mid.le (le_max_left _ _),min_le_left _ _⟩

theorem ga {x : ℝ} (h : x ≤ b₀) : g x = 0 := by
  rw [g,trim,max_eq_left h,min_eq_right b_mid.le,g_left]

theorem gb {x : ℝ} (h : x ∈ Icc b₀ top) : g x = poly x := by
  rw [g,trim,max_eq_right h.1,min_eq_right h.2]

theorem gc {x : ℝ} (h : top ≤ x) : g x = 1.59591266004424 := by
  rw [g,trim,max_eq_right (b_mid.le.trans h),min_eq_left h,g_right]

theorem rising_g : Monotone g := by
  intro x y h
  exact rising (inside x) (inside y) (by unfold trim; gcongr)

theorem g_range (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1.596 := by
  have a := rising ⟨le_rfl,b_mid.le⟩ (inside x) (inside x).1
  have b := rising (inside x) ⟨b_mid.le,le_rfl⟩ (inside x).2
  rw [g_left] at a
  rw [g_right] at b
  exact ⟨a,b.trans (by norm_num)⟩

theorem g_floor (x : ℝ) (h : 2*b₀ ≤ x) : 0.5344 ≤ g x := by
  have e := rising_g h
  rw [gb ⟨b_pair.le,b_hi.le⟩] at e
  exact g_double.trans e

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.g_floor
