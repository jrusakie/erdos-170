module

public import Ruler170.GramBandTaylor

/-! Dos primitivas normalizadas convierten el error de la onda en error de celda. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Band
open Ruler170.Forms Ruler170.Spectral
open Ruler170.Stationary (b₀)

private theorem increase {f g : ℝ → ℝ} (D : ∀ t, HasDerivAt f (g t) t)
    (e : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) (s : ℝ) (p : s ∈ Icc (0:ℝ) 1) : f 0 ≤ f s := by
  have H : MonotoneOn f (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc ..)
      (fun t _ ↦ (D t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (D t).hasDerivWithinAt)
      (fun t ht ↦ e _ (interior_subset ht))
  exact H (left_mem_Icc.mpr zero_le_one) p p.1

theorem primitive_bound {f g : ℝ → ℝ} {M : ℝ} {n : ℕ}
    (D : ∀ t, HasDerivAt f (g t) t) (q : f 0 = 0)
    (e : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ M*t^n)
    (s : ℝ) (p : s ∈ Icc (0:ℝ) 1) :
    |f s| ≤ (M/((n:ℝ)+1))*s^(n+1) := by
  let F (t : ℝ) := M/((n:ℝ)+1)*t^(n+1)
  have E (t : ℝ) : HasDerivAt F (M*t^n) t := by
    unfold F
    convert (((hasDerivAt_id' t).pow (n+1)).const_mul (M/((n:ℝ)+1))) using 1
    push_cast
    simp only [mul_one]
    field_simp
  have h : F 0 = 0 := by simp [F]
  have L := increase (g := fun t ↦ M*t^n+g t) (fun t ↦ (E t).add (D t))
    (fun t ht ↦ by linarith only [(abs_le.mp (e t ht)).1]) s p
  have U := increase (g := fun t ↦ M*t^n-g t) (fun t ↦ (E t).sub (D t))
    (fun t ht ↦ sub_nonneg.mpr (abs_le.mp (e t ht)).2) s p
  change F 0 + f 0 ≤ F s + f s at L
  change F 0 - f 0 ≤ F s - f s at U
  change |f s| ≤ F s
  rw [abs_le]
  constructor <;> linarith only [L,U,q,h]

def meanG (z t : ℝ) := (G (z+dx*t) - G (z-dx*t))/(2*dx)
def meanH (z t : ℝ) := (H (z+dx*t) - 2*H z + H (z-dx*t))/(2*dx^2)
def firstApprox (z t : ℝ) := wave z*t + coeffTwo z*t^3/3 + coeffFour z*t^5/5
def nextApprox (z t : ℝ) := wave z*t^2/2 + coeffTwo z*t^4/12 + coeffFour z*t^6/30

theorem meanG_diff (z t : ℝ) : HasDerivAt (meanG z) (evenWave z t) t := by
  have l := (G_diff _).comp t (((hasDerivAt_id' t).const_mul dx).const_add z)
  have r := (G_diff _).comp t (((hasDerivAt_id' t).const_mul dx).const_sub z)
  convert (l.sub r).div_const (2*dx) using 1
  · rfl
  unfold evenWave
  have := dx_pos
  field_simp
  ring

theorem meanH_diff (z t : ℝ) : HasDerivAt (meanH z) (meanG z t) t := by
  have l := (H_diff _).comp t (((hasDerivAt_id' t).const_mul dx).const_add z)
  have r := (H_diff _).comp t (((hasDerivAt_id' t).const_mul dx).const_sub z)
  convert ((l.sub_const (2*H z)).add r).div_const (2*dx^2) using 1
  · rfl
  unfold meanG
  have := dx_pos
  field_simp
  ring

theorem firstApprox_diff (z t : ℝ) : HasDerivAt (firstApprox z) (waveApprox z t) t := by
  have d := hasDerivAt_id' t
  unfold firstApprox waveApprox
  convert ((d.const_mul (wave z)).add (((d.pow 3).const_mul (coeffTwo z)).div_const 3)).add
    (((d.pow 5).const_mul (coeffFour z)).div_const 5) using 1
  norm_num
  ring

theorem nextApprox_diff (z t : ℝ) : HasDerivAt (nextApprox z) (firstApprox z t) t := by
  have d := hasDerivAt_id' t
  unfold nextApprox firstApprox
  convert ((((d.pow 2).const_mul (wave z)).div_const 2).add
    (((d.pow 4).const_mul (coeffTwo z)).div_const 12)).add
    (((d.pow 6).const_mul (coeffFour z)).div_const 30) using 1
  norm_num
  ring

theorem primitive_error (z : ℝ) : |meanH z 1 - nextApprox z 1| ≤ 8e-8/56 := by
  have h := primitive_bound (f := fun t ↦ meanG z t - firstApprox z t)
    (g := fun t ↦ evenWave z t - waveApprox z t)
    (fun t ↦ (meanG_diff z t).sub (firstApprox_diff z t))
    (by simp [meanG,firstApprox]) (M := 8e-8) (n := 6)
    (fun t ht ↦ wave_error z (by rw [abs_of_nonneg ht.1]; linarith only [ht.2]))
  have q := primitive_bound (f := fun t ↦ meanH z t - nextApprox z t)
    (g := fun t ↦ meanG z t - firstApprox z t)
    (fun t ↦ (meanH_diff z t).sub (nextApprox_diff z t))
    (by simp [meanH,nextApprox]; left; ring) h 1 (right_mem_Icc.mpr zero_le_one)
  norm_num at q ⊢
  exact q

end Ruler170.Wirtinger.Band
open Ruler170.Wirtinger.Band
#check @primitive_error
#print axioms primitive_bound
#print axioms primitive_error
