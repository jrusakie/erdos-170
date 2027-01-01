module

public import Ruler170.ShareWidth

/-!
# Pointwise suprema for the two interactions

Including zero gives the least nonnegative majorant. This also fixes
its value on an empty set. All arguments are bounded Borel tests.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def ceiling (f : Test) (I : Set ℝ) : ℝ := sSup (insert 0 (f.val '' I))

theorem bounded (f : Test) (I : Set ℝ) : BddAbove (insert (0:ℝ) (f.val '' I)) := by
  obtain ⟨C,c⟩ := (good f).bdd
  refine ⟨C,fun x hx ↦ ?_⟩
  rcases hx with rfl | ⟨t,_,rfl⟩
  · exact (abs_nonneg _).trans (c 0)
  exact (le_abs_self _).trans (c _)

theorem ceiling_pos (f : Test) (I : Set ℝ) : 0 ≤ ceiling f I :=
  le_csSup (bounded f I) (mem_insert _ _)

theorem below (f : Test) {I : Set ℝ} {x : ℝ} (a : x ∈ I) : f.val x ≤ ceiling f I :=
  le_csSup (bounded f I) (mem_insert_of_mem _ (mem_image_of_mem _ a))

theorem least {f : Test} {I : Set ℝ} {a : ℝ} (h : 0 ≤ a) (e : ∀ t ∈ I, f.val t ≤ a) :
    ceiling f I ≤ a := by
  apply csSup_le (insert_nonempty _ _)
  rintro t (rfl | ⟨x,hx,rfl⟩)
  · exact h
  exact e x hx

variable {s : Setting} (w : Corners s) (k : Tilt)

def loss := lowerPhi s k - s.β • mean k.K w.Y

theorem floor (d : Localization.Data s.a s.b s.μ) {I : Set ℝ} {x : ℝ} (a : x ∈ I) :
    -ceiling (loss w k) I ≤ (s.tests d k w).g.val x := by
  have E := below (loss w k) a
  change (lowerPhi s k).val x - s.β * (mean k.K w.Y).val x ≤ _ at E
  change _ ≤ (mean k.H s.sourceTest).val x + s.β * (mean k.K w.Y).val x
  linarith only [E,(phi s k x).1]

def hill : Prop := MonotoneOn w.W.val (Icc s.b (s.b+0.11))

theorem W_positive {x : ℝ} (a : x ∈ Icc s.b 1.2) : 0 ≤ w.W.val x := by
  linarith only [w.low.1 x a,w.high.1 x a]

theorem W_order (h : hill w) {x y : ℝ} (l : -s.b < x) (u : y ≤ s.b + 0.11) (c : x ≤ y) :
    w.W.val x ≤ w.W.val y := by
  by_cases a : s.b ≤ x
  · exact h ⟨a,c.trans u⟩ ⟨a.trans c,u⟩ c
  rw [w.leftW x (abs_lt.mpr ⟨l,not_le.mp a⟩)]
  by_cases e : s.b ≤ y
  · exact W_positive w ⟨e,by linarith only [u,s.b_le]⟩
  rw [w.leftW y (abs_lt.mpr ⟨l.trans_le c,not_le.mp e⟩)]

theorem order (h : hill w) : MonotoneOn (mean k.K w.W).val (Icc 0 s.b) := by
  intro x hx y hy a
  rw [mean_apply,mean_apply]
  apply integral_mono_ae (mean_int _ _ _) (mean_int _ _ _)
  filter_upwards [k.band] with z hz
  have b : 0.160103 ≤ s.b := s.sol.1.start.1
  exact W_order w h (by linarith only [hx.1,hz.2,b]) (by linarith only [hy.2,hz.1])
    (sub_le_sub a le_rfl)

end Ruler170.Shares
#print axioms Ruler170.Shares.order
