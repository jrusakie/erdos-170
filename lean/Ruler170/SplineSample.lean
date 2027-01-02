module

public import Ruler170.SplineTrack

/-! Aplicación del control por la cuarta derivada a dos columnas enteras. -/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

noncomputable section

def marked (g M : ℝ) : ℝ := g / 240000 + M / 76800000000

theorem Track.of_nodes {f g m : ℝ → ℝ} {M : ℝ} {w z : Word} {a b : ℕ → ℤ}
    (p : Twice f g) (q : Twice g m) (hm : ∀ x ∈ Icc (0:ℝ) 1, -M ≤ m x)
    (hM : 0 ≤ M) (r : w.Rep a) (s : z.Rep b)
    (left : ∀ j ≤ 200, (a j:ℝ) ≤ (S:ℝ)*f (tick j))
    (right : ∀ j ≤ 200, (S:ℝ)*marked (g (tick j)) M ≤ (b j:ℝ)) :
    (smooth w z).Under f := by
  refine ⟨fun _ ↦ a,fun _ ↦ b,fun _ ↦ r,fun _ ↦ s,?_⟩
  intro x j hx u v i k e c
  have ab : tick j < tick (j+1) := sub_pos.mp (by rw [tick_step]; norm_num)
  have cut : Icc (tick j) (tick (j+1)) ⊆ Icc (0:ℝ) 1 := by
    refine Icc_subset_Icc (by unfold tick; positivity) ?_
    have d : ((j+1:ℕ):ℝ) ≤ 200 := by exact_mod_cast hx.bound
    unfold tick
    linarith only [d]
  have z₀ := p.cubic q ab (fun y hy ↦ hm y (cut hy)) hM i k e
  rw [c,tick_step] at z₀
  have u₀ := mul_le_mul_of_nonneg_left (left j hx.bound.le) i
  have v₀ := mul_le_mul_of_nonneg_left (left (j+1) hx.bound) k
  have u₁ := mul_le_mul_of_nonneg_left (right j hx.bound.le) (by positivity : 0 ≤ u*v*(1+u))
  have v₁ := mul_le_mul_of_nonneg_left (right (j+1) hx.bound) (by positivity : 0 ≤ u*v*(1+v))
  unfold marked at u₁ v₁
  linear_combination u₀ + v₀ + u₁ + v₁ + (S:ℝ)*z₀

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Track.of_nodes
#print axioms Track.of_nodes
