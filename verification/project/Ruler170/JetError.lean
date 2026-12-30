module

public import Ruler170.JetCompact

/-!
# Propagating the source errors to a convolution
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem simple {x y u v M N a b : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ N) (hu : |u-x| ≤ a) (hv : |v-y| ≤ b) :
    |u*v-x*y| ≤ a*(N+b)+M*b := by
  have E : |v| ≤ N+b := by
    rw [← sub_add_cancel v y]
    exact (abs_add_le _ _).trans ((add_le_add hv hy).trans (add_comm _ _).le)
  rw [show u*v-x*y = (u-x)*v+x*(v-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hu E (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem eval_pair (u v : Train) (s r : ℤ) (t x : ℝ) :
    evalT u s x * evalT v r (t-x) = (read u x * read v (t-x))/((s*r:ℤ):ℝ) := by
  rw [evalT,evalT,Int.cast_mul,div_mul_div_comm]

theorem eval_mix (u v : Train) (s r : ℤ) (t : ℝ) :
    evalT (mix u v) (s*r) t = conv (evalT u s) (evalT v r) t := by
  rw [evalT,← train_conv,conv,conv]
  simp_rw [eval_pair,integral_div]

namespace Near

variable {u v : Train} {s r : ℤ} {f g : ℝ → ℝ} {M N a b : ℝ}
    (F : Near u s f M a) (G : Near v r g N b)
include F G

theorem error {t : ℝ} (h : t ≤ 2) :
    |evalT (mix u v) (s*r) t - conv f g t| ≤ 2*(a*(N+b)+M*b) := by
  have L : Integrable (fun x ↦ evalT u s x * evalT v r (t-x)) := by
    simp_rw [eval_pair]
    exact (train_int u v t).div_const _
  rw [eval_mix,conv,conv,← integral_sub L (F.integrable G h)]
  apply dominates
  filter_upwards [F.close,move_ae t G.close] with x p q
  by_cases e : x ∈ Icc (0:ℝ) 2
  · have R : t-x ≤ 2 := by linarith only [e.1,h]
    rw [indicator_of_mem e]
    exact simple (F.size _ e.2) (G.size _ R) (p e.2) (q R)
  have E : x < 0 ∨ t-x < 0 := by
    rw [Set.mem_Icc,not_and_or] at e
    rcases e with l|l <;> [left;right] <;> linarith
  rw [indicator_of_notMem e,F.off G t x E]
  rcases E with i|i
  · rw [vanishes u s _ i,zero_mul,sub_zero,abs_zero]
  rw [vanishes v r _ i,mul_zero,sub_zero,abs_zero]

theorem compose :
    Near (mix u v) (s*r) (conv f g) (2*(M*N)) (2*(a*(N+b)+M*b)) := by
  have A := F.pos
  have B := G.pos
  have a₀ := F.nonneg
  have b₀ := G.nonneg
  refine ⟨?_,?_,fun t h ↦ dominates (ae_of_all _ (F.area G h)),by positivity,
    ae_of_all _ fun _ h ↦ F.error G h⟩
  · have H : StronglyMeasurable (fun z : ℝ × ℝ ↦ f z.2 * g (z.1-z.2)) :=
      ((F.meas.comp measurable_snd).mul
        (G.meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    exact H.integral_prod_right'.measurable
  intro t h
  have C : (fun x ↦ f x * g (t-x)) = fun _ ↦ 0 := by
    funext x
    exact F.off G t x ((lt_or_ge x 0).imp_right fun l ↦ by linarith)
  rw [conv,C,integral_zero]

end Near

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Near.compose
