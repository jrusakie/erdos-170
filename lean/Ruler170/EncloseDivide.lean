module

public import Ruler170.EncloseUniform

/-!
# Joining the four smooth intervals without differentiating at a corner
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def Span (x y : ℝ) : Prop :=
  (y ≤ b₀ ∨ b₀ ≤ x) ∧ (y ≤ 2*b₀ ∨ 2*b₀ ≤ x) ∧ (y ≤ top ∨ top ≤ x)

def Join (R : ℝ → ℝ → Prop) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → R x y → R y z → R x z

theorem insert_cut {R : ℝ → ℝ → Prop} (h : Join R) (t x y : ℝ) (e : x ≤ y)
    (test : ∀ u v, x ≤ u → v ≤ y → u ≤ v → (v ≤ t ∨ t ≤ u) → R u v) : R x y := by
  rcases le_total y t with a|a
  · exact test x y le_rfl le_rfl e (.inl a)
  rcases le_total t x with b|b
  · exact test x y le_rfl le_rfl e (.inr b)
  exact h x t y b a (test x t le_rfl a b (.inl le_rfl)) (test t y b le_rfl a (.inr le_rfl))

theorem unite {R : ℝ → ℝ → Prop} (h : Join R)
    (test : ∀ x y, x ≤ y → Span x y → R x y) {x y : ℝ} (e : x ≤ y) : R x y := by
  apply insert_cut h b₀ x y e
  intro u v _ _ p a
  apply insert_cut h (2*b₀) u v p
  intro s t us tv q b
  apply insert_cut h top s t q
  intro l r sl rt z c
  exact test l r z ⟨a.imp (fun i ↦ rt.trans (tv.trans i)) (fun i ↦ i.trans (us.trans sl)),
    b.imp (fun i ↦ rt.trans i) (fun i ↦ i.trans sl),c⟩

theorem increasing {f : ℝ → ℝ} (h : ∀ x y, x ≤ y → Span x y → f x ≤ f y) :
    Monotone f := by
  intro x y e
  exact unite (R:=fun u v ↦ f u ≤ f v) (fun _ _ _ _ _ a b ↦ le_trans a b) h e

def Trapped (f d : ℝ → ℝ) (x y : ℝ) : Prop :=
  d x * (y-x) ≤ f y - f x ∧ f y - f x ≤ d y * (y-x)

theorem joint {f d : ℝ → ℝ} (h : Monotone d) : Join (Trapped f d) := by
  intro x y z a b m n
  have p := mul_le_mul_of_nonneg_right (h a) (sub_nonneg.mpr b)
  have q := mul_le_mul_of_nonneg_right (h b) (sub_nonneg.mpr a)
  exact ⟨by linarith only [m.1,n.1,p],by linarith only [m.2,n.2,q]⟩

def Regular (f d : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ x, x ≠ b₀ → x ≠ 2*b₀ → x ≠ top → HasDerivAt f (d x) x

theorem support_lines {f d : ℝ → ℝ} (H : Regular f d) (h : Monotone d)
    {x y : ℝ} (e : x ≤ y) : Trapped f d x y := by
  refine unite (joint h) ?_ e
  intro u v a t
  rcases a.eq_or_lt with rfl|a
  · simp [Trapped]
  have C : ∀ z ∈ Ioo u v, HasDerivAt f (d z) z := by
    intro z b
    have m (q : ℝ) (s : v ≤ q ∨ q ≤ u) : z ≠ q := by
      exact s.elim (fun w ↦ (b.2.trans_le w).ne) (fun w ↦ (w.trans_lt b.1).ne')
    exact H.2 z (m _ t.1) (m _ t.2.1) (m _ t.2.2)
  obtain ⟨z,zv,hz⟩ := exists_hasDerivAt_eq_slope f d a H.1.continuousOn C
  have p := sub_pos.mpr a
  rw [Trapped,← (eq_div_iff p.ne').mp hz]
  exact ⟨mul_le_mul_of_nonneg_right (h zv.1.le) p.le,
    mul_le_mul_of_nonneg_right (h zv.2.le) p.le⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.support_lines
