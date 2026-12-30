module

public import Ruler170.Branches
public import Ruler170.ResidualRows

/-!
# The dual rows on a pair of finite lists

Here both inputs are arbitrary. No representation of the second input as
a convolution is needed. The signs match the residual "target minus rows".
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Branches
open Harmonic

variable {μ ν : Measure ℝ} {p : Schedule} {t u v θ D l h : ℝ}

theorem Frame.mass (f : Frame p μ ν) :
    μ.real univ ≤ √2.43677664 ∧ ν.real univ ≤ 0.43677664 ∧
    2+1.56027794204*1.5610178219 ≤
      (1.56027794204+1.5610178219)*μ.real univ-ν.real univ ∧
    ∀ q : ℝ, -2-q^2 ≤ 2*q*μ.real univ+ν.real univ := by
  have b : μ.real univ ≤ 1.5610178219 := by
    exact le_of_sq_le_sq (f.cap.trans (by norm_num)) (by norm_num)
  refine ⟨le_sqrt_of_sq_le f.cap,by linarith only [f.total,f.cap],?_,fun q ↦ ?_⟩
  · linarith only [f.total,mul_nonneg (sub_nonneg.mpr f.range) (sub_nonneg.mpr b)]
  linarith only [f.total,sq_nonneg (μ.real univ+q)]

theorem Tone.disk (k : Tone t μ ν) (x y : ℝ) :
    -box t-(x^2+y^2) ≤ (∫ s, score t s ∂ν) + 2*(x * re μ t + y * im μ t) := by
  have E := k.1
  unfold power at E
  linarith only [E,sq_nonneg (re μ t+x),sq_nonneg (im μ t+y)]

theorem Tone.cuts (k : Tone t μ ν) (p : 0 ≤ l) (q : 0 < h) (e : power μ t ∈ Icc l h)
    (a : sector μ t θ D) (b : D ≤ π/2) :
    cos D * (center l h + Harmonic.scale l h * box t) ≤
      project μ t θ - Harmonic.scale l h * cos D * (∫ x, score t x ∂ν) ∧
    0 ≤ sin D * project μ t θ + cos D * normal μ t θ ∧
    0 ≤ sin D * project μ t θ - cos D * normal μ t θ := by
  obtain ⟨E,Z⟩ := sector_lines p q e a b
  rw [k.1] at E
  exact ⟨by linarith only [E],Z⟩

theorem End.weighted (k : End t μ) (p : 0 < t) (q : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*√(u*v*t) ≤ u*μ.real (Ico 0 t)+v*μ.real (Ioc (1-t) 1) := by
  have x : 0 ≤ μ.real (Ico 0 t) := measureReal_nonneg
  have y : 0 ≤ μ.real (Ioc (1-t) 1) := measureReal_nonneg
  have r := mul_le_mul_of_nonneg_left (k p q) (mul_nonneg hu hv)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [r,sq_nonneg (u*μ.real (Ico 0 t)-v*μ.real (Ioc (1-t) 1))]

/-- A positive projection uses the upper modulus. A nonpositive one uses
the lower. The statement does not divide by a possibly zero modulus. -/
theorem project_bound {X Y z R φ : ℝ} (a : phase μ t φ)
    (e : power μ t ∈ Icc l h) (b : z ≤ X*re μ t+Y*im μ t)
    (v : X = R*cos θ) (w : Y = R*sin θ) (s : 0 < R) :
    z ≤ R * √(if 0 < z then h else l) * cos (φ-θ) := by
  have E := (projection a θ).1
  have H : z ≤ R * √(power μ t) * cos (φ-θ) := by
    rw [mul_assoc,← E]
    unfold project
    rw [v,w] at b
    linarith only [b]
  split_ifs with p
  · have c : 0 ≤ cos (φ-θ) := by
      by_contra! h
      exact (not_le_of_gt (p.trans_le H)) (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le)
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e.2) s.le) c)
  by_cases c : 0 ≤ cos (φ-θ)
  · exact (le_of_not_gt p).trans (mul_nonneg (by positivity) c)
  exact H.trans (mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e.1) s.le) (le_of_not_ge c))

/-- Projection cuts on the circle, not in an arbitrarily chosen chart. -/
theorem project_arc {φ x : ℝ} (h : x ≤ cos (φ-θ)) :
    x ≤ 1 ∧ ∃ n : ℤ, |φ-(θ+n*(2*π))| ≤ arccos x := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos (φ-θ) (-π)
  rw [zsmul_eq_mul] at hn
  have b : |φ-θ+n*(2*π)| ≤ π := abs_le.mpr ⟨hn.1.le,by linarith only [hn.2]⟩
  refine ⟨h.trans (cos_le_one _),-n,?_⟩
  rw [Int.cast_neg,show φ-(θ+ -↑n*(2*π)) = φ-θ+↑n*(2*π) by ring,
    ← arccos_cos (abs_nonneg _) b,cos_abs,cos_add_int_mul_two_pi]
  exact arccos_le_arccos h

open Ruler170.Borel

/-- Apply the exact residual test to any pair of input lists in a branch. -/
theorem Frame.dual {ι : Type} [Fintype ι] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {j k : ℕ} {f g : Test} {F G : ι → Test} {b w : ι → ℝ} {O P : Set ℝ} {r : ℝ}
    (m : Frame p μ ν) (X : Quadrature.Small j μ) (Y : Quadrature.Small k ν)
    (a : ∀ i, b i ≤ action μ (F i) + action ν (G i)) (q : ∀ i, 0 ≤ w i)
    (t : Trace O f F) (s : Trace P g G) (l₀ : l ≤ 0) (r₀ : r ≤ 0)
    (L : ∀ x ∈ O, l ≤ f.val x - ∑ i, w i*(F i).val x)
    (R : ∀ y ∈ P, r ≤ g.val y - ∑ i, w i*(G i).val y) :
    (∑ i, w i*b i) + √2.43677664*l + 0.43677664*r ≤ action μ f + action ν g :=
  Branches.dual X.carries Y.carries m.mass.1 m.mass.2.1 a q t s l₀ r₀ L R

end Ruler170.Branches
#print axioms Ruler170.Branches.Frame.dual
#print axioms Ruler170.Branches.Tone.cuts
#print axioms Ruler170.Branches.project_arc
