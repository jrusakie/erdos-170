module

public import Ruler170.LaplaceOffset

/-! Reglas para demostrar el disco descentrado en tramos de la diferencia. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

variable {s : ℂ} {c K x A R y : ℝ}

/-- En la primera zona se conserva el cociente de las pérdidas y se puede
    trabajar con ambos numeradores nulos en el origen. -/
theorem offset_near (c0 : 0 ≤ c) (k : 0 ≤ K)
    (h : cosh (s.re*x) - 1 ≤ A*loss freq x) (t : loss s.im x ≤ R*loss freq x)
    (r : 0 ≤ R+2*A-2*c) (b : (A+c)^2 + R*(R+2*A-2*c) ≤ K^2) :
    ‖offsetWave s c x‖ ≤ K * loss freq x := by
  let L := loss freq x
  let C := cosh (s.re*x)-1
  let D := loss s.im x
  have l : 0 ≤ L := loss_nonneg _ _
  have f : 0 ≤ C := sub_nonneg.mpr (one_le_cosh _)
  have g : 0 ≤ D := loss_nonneg _ _
  have u : C+c*L ≤ (A+c)*L := by rw [add_mul]; exact add_le_add_left h _
  have z : D+2*C-2*c*L*(1+C) ≤ (R+2*A-2*c)*L := by
    change C ≤ A*L at h
    change D ≤ R*L at t
    linarith only [h,t,mul_nonneg (mul_nonneg c0 l) f]
  have v := mul_le_mul_of_nonneg_left z g
  have w := mul_le_mul_of_nonneg_right t (mul_nonneg r l)
  have j := pow_le_pow_left₀ (add_nonneg f (mul_nonneg c0 l)) u 2
  have m := mul_le_mul_of_nonneg_right b (sq_nonneg L)
  apply le_of_sq_le_sq _ (mul_nonneg k l)
  rw [offset_factor]
  change (C+c*L)^2 + D*(D+2*C-2*c*L*(1+C)) ≤ (K*L)^2
  change D*((R+2*A-2*c)*L) ≤ R*L*((R+2*A-2*c)*L) at w
  linarith only [j,v,w,m]

theorem offset_middle (k : 0 ≤ K) (z : 1 ≤ c * loss freq x)
    (e : cosh (s.re*x) - 1 ≤ (K-c)*loss freq x) :
    ‖offsetWave s c x‖ ≤ K * loss freq x := by
  have f := one_le_cosh (s.re*x)
  have u : loss s.im x ≤ 2 := by unfold loss score; linarith only [neg_one_le_cos (s.im*x)]
  have r : loss s.im x + 2*(cosh (s.re*x)-1) -
      2*c*loss freq x*(1+(cosh (s.re*x)-1)) ≤ 0 := by
    linarith only [u,mul_le_mul_of_nonneg_right z (zero_le_one.trans f)]
  apply le_of_sq_le_sq _ (mul_nonneg k (loss_nonneg _ _))
  rw [offset_factor]
  apply le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (loss_nonneg _ _) r))
  exact pow_le_pow_left₀ (by linarith only [f,z]) (by linarith only [e]) 2

theorem offset_far {U : ℝ} (k : 0 ≤ K) (c0 : 0 ≤ c)
    (l : 1 ≤ loss freq x) (z : cos (s.im*x) ≤ 0)
    (e : cosh (s.re*x) + 1 ≤ U) (v : U^2+c^2 ≤ K^2) :
    ‖offsetWave s c x‖ ≤ K * loss freq x := by
  have h := one_le_cosh (s.re*x)
  have a : cosh (s.re*x)*cos (s.im*x) - 1 ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h) z).trans zero_le_one)
  have b := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) c0) (zero_le_one.trans l)) a
  have J : cosh (s.re*x)-cos (s.im*x) ≤ U * loss freq x :=
    (le_trans (by linarith only [neg_one_le_cos (s.im*x)]) e).trans
      (le_mul_of_one_le_right (by linarith only [h,e]) l)
  have H := pow_le_pow_left₀ (by linarith only [h,z]) J 2
  apply le_of_sq_le_sq _ (mul_nonneg k (zero_le_one.trans l))
  rw [offset_square]
  linarith only [H,b,mul_le_mul_of_nonneg_right v (sq_nonneg (loss freq x))]

/-- En un prefijo se compara la parte hiperbólica con una sola evaluación. -/
theorem loss_prefix (p : 0 ≤ y) (r : y ≤ 1) (u : x ∈ Icc (0:ℝ) 1) :
    x^2 * loss freq y ≤ loss freq (y*x) := by
  have f := freq_pos
  let v := freq*y/2
  have a : 0 ≤ v := by unfold v; positivity
  have b : v ≤ π := by
    unfold v
    linarith only [mul_le_of_le_one_right f.le r,band.2.1]
  have d : x * sin v ≤ sin (v*x) := by
    rcases a.eq_or_lt with k|k
    · simp [← k]
    apply le_of_mul_le_mul_left _ k
    linarith only [chord (mul_nonneg a u.1) (mul_le_of_le_one_right a u.2) b]
  have m := pow_le_pow_left₀ (mul_nonneg u.1 (sin_nonneg_of_nonneg_of_le_pi a b)) d 2
  rw [mul_pow] at m
  rw [loss,score,loss,score,shift,shift (freq*(y*x)),show freq*(y*x)/2 = v*x by unfold v; ring]
  unfold v at *
  linarith only [m]

theorem hyper_prefix {a : ℝ} (a0 : 0 ≤ a) (p : 0 < y) (r : y ≤ 1)
    (u : x ∈ Icc 0 y) (g : 0 ≤ A) (e : cosh (a*y)-1 ≤ A*loss freq y) :
    cosh (a*x)-1 ≤ A*loss freq x := by
  have v : x/y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg u.1 p.le,(div_le_one p).mpr u.2⟩
  have H := hyper_loss (mul_nonneg a0 p.le) v
  have L := loss_prefix p.le r v
  rw [mul_assoc,mul_div_cancel₀ _ p.ne'] at H
  rw [mul_div_cancel₀ _ p.ne'] at L
  linarith only [H,mul_le_mul_of_nonneg_left e (sq_nonneg (x/y)),mul_le_mul_of_nonneg_left L g]

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @offset_near
#print axioms offset_near
#print axioms offset_middle
#print axioms offset_far
#print axioms hyper_prefix
