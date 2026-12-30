module

public import Ruler170.SplineFourier

/-! Uso de los tres recorridos de una misma tabla de Laplace. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

def rate (b : Gaussian) : Rate := ⟨b.x^2-b.y^2, 2*b.x*b.y, (D:ℤ)^2⟩

def dampCode (b : Gaussian) (x y X Y : ℤ) :=
  table ((slab x).scale 1000000) ((slab y).scale 1000000) (rate b) X Y

noncomputable section

theorem exactRate (b : Gaussian) : (rate b).Exact ((point b)^2) := by
  refine ⟨show (0:ℤ) < (D:ℤ)^2 by decide,?_,?_⟩
  · rw [sq,Complex.mul_re,re_point,im_point]
    unfold rate
    push_cast
    ring
  rw [sq,Complex.mul_im,re_point,im_point]
  unfold rate
  push_cast
  ring

theorem upscale {x : ℤ} {z : ℝ} (h : |(x:ℝ)-Gaussian.unit*z| ≤ 3200) :
    Close z (1000000*x) := by
  unfold Close
  rw [Int.cast_mul,Int.cast_ofNat,show (S:ℝ) = 1000000*Gaussian.unit by norm_num [S,Gaussian.unit],
    mul_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1000000)).trans (by norm_num [tol])

variable {b : Gaussian} {t : Ruler170.Harmonic.Laplace.Trace} {f : ℝ → ℝ} {J : ℕ → ℕ} {w : ℂ}
  (a : Allowed b) (v : t.Valid b)

include a
theorem damp_under (p : Ruler170.Harmonic.Laplace.Path f J) (h : Continuous f) (nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (u : Spin (fun x ↦ damp (point b) (f x)) w) (r : w^2 = (point b)^2)
    {x y : ℤ} (hx : (slab x).Rep (fun j ↦ (ray b (J j)).x))
    (hy : (slab y).Rep (fun j ↦ (ray b (J j)).y)) (X Y : ℤ) :
    (dampCode b x y X Y).Under (view X Y (point b) h).val := by
  have E : (rate b).Exact (w^2) := r ▸ exactRate b
  have e (i : ℕ) (g : i ≤ 200) := ray_components a (p.lim i g)
  apply Track.Under.weaken (g := (view X Y (point b) h).val)
    (table_ok X Y u (fun i j ↦ damp_norm a.real (nn _ j)) E
      (hx.scale 1000000) (hy.scale 1000000) ?_ ?_)
  · intro j k
    simp only [view,indicator_of_mem k,le_refl]
  · intro j k
    rw [← p.nodes j k]
    exact upscale (e j k).1
  intro _ j k
  rw [← p.nodes j k]
  exact upscale (e j k).2

include v
theorem direct_under (X Y : ℤ) :
    (dampCode b t.lx t.ly X Y).Under (view X Y (point b) continuous_id).val := by
  apply damp_under a direct continuous_id (fun _ hx ↦ hx.1) (w := -point b) _
    (neg_sq _) v.1 v.2.1 X Y
  exact ⟨0,by simp [damp]⟩

theorem reverse_under (X Y : ℤ) :
    (dampCode b t.rx t.ry X Y).Under (view X Y (point b)
      (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ 1-x))).val := by
  apply damp_under a reverse _ (fun _ hx ↦ sub_nonneg.mpr hx.2) (w := point b) _
    rfl v.2.2.1 v.2.2.2.1 X Y
  refine ⟨-point b,?_⟩
  funext x
  unfold damp
  congr 1
  push_cast
  ring

theorem forward_under (X Y : ℤ) :
    (dampCode b t.sx t.sy X Y).Under (view X Y (point b)
      (continuous_const.add continuous_id : Continuous (fun x : ℝ ↦ 1+x))).val := by
  apply damp_under a forward _ (fun _ hx ↦ add_nonneg zero_le_one hx.1)
    (w := -point b) _ (neg_sq _) v.2.2.2.2.1 v.2.2.2.2.2.1 X Y
  refine ⟨-point b,?_⟩
  funext x
  unfold damp
  congr 1
  push_cast
  ring

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @reverse_under
#print axioms direct_under
#print axioms reverse_under
#print axioms forward_under
