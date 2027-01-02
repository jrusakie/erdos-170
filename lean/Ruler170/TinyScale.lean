module

public import Ruler170.TinyFees

/-! Homogeneidad de momentos, signos y fuga al normalizar los dos perfiles. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Ruler170.Affine.Spill
open Filter
open scoped Topology
open Strip
namespace Tiny

def reduce (c : ℝ) (p : Pair) : Pair := fun i x ↦ c*p i x

variable {c w : ℝ} {p : Pair}

theorem reduce_support (s : ∀ i, Support w (p i)) (c : ℝ) (i : Fin 2) :
    Support w (reduce c p i) := by
  obtain ⟨M,H⟩ := (s i).regular.good.bdd
  refine ⟨⟨⟨measurable_const.mul (s i).regular.good.meas,|c| * M,fun x ↦ ?_⟩,
    (s i).regular.first.const_mul c⟩,fun x ↦ by rw [reduce,(s i).even];rfl,
    fun x hx ↦ by rw [reduce,(s i).off _ hx,mul_zero]⟩
  rw [reduce,abs_mul]
  exact mul_le_mul_of_nonneg_left (H x) (abs_nonneg _)

theorem reduce_norm (p : Pair) (c : ℝ) : squareMass (reduce c p) = c^2*squareMass p := by
  simp only [squareMass,reduce,integral_const_mul,mul_pow,Finset.mul_sum]

theorem reduce_spread (p : Pair) (c : ℝ) : dispersion (reduce c p) = c^2*dispersion p := by
  simp only [dispersion,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mass,two,reduce,mul_assoc,integral_const_mul]
  ring

theorem reduce_fourth (p : Pair) (c : ℝ) : fourth (reduce c p) = c^2*fourth p := by
  simp only [fourth,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mass,two,four,reduce,mul_assoc,integral_const_mul]
  ring

theorem reduce_kernel (p : Pair) (c a z : ℝ) :
    kernel (reduce c p) a z = c^2 * kernel p a z := by
  rw [kernel,kernel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Stationary.corr,Stationary.corr,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [reduce,tilted]
  ring

theorem reduce_signs {a : ℝ} (s : Signs p a w) (c : ℝ) : Signs (reduce c p) a w := by
  intro x hx
  rw [reduce_kernel,reduce_kernel,mul_left_comm (1.3:ℝ)]
  exact ⟨mul_nonneg (sq_nonneg c) (s x hx).1,mul_le_mul_of_nonneg_left (s x hx).2 (sq_nonneg c)⟩

theorem reduce_le {x y : ℝ} (a : 0 ≤ c) (b : c ≤ 1) (u : x ≤ y) (l : 0 ≤ y) :
    c^2*x ≤ y := (mul_le_mul_of_nonneg_left u (sq_nonneg c)).trans
      (mul_le_of_le_one_left l (by simpa using pow_le_pow_left₀ a b 2))

theorem reduce_wave (p : Pair) (c a z : ℝ) (i : Fin 2) :
    wave (tilted a (reduce c p i)) z = (c:ℂ)*wave (tilted a (p i)) z := by
  rw [Filtration.wave,Filtration.wave,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [tilted,reduce,Complex.ofReal_mul]
  ring

theorem reduce_tail {r D v : ℝ} (a : 0 ≤ c) (b : c ≤ 1)
    (u : Tail p r D v) (l : 0 ≤ v) : Tail (reduce c p) r D v := by
  intro x hx
  simp only [reduce_wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,mul_pow,
    ← Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (reduce_le a b (u x hx) (by positivity))
  ring

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.reduce_norm
#check @Ruler170.FinitePoly.Tiny.reduce_fourth
#check @Ruler170.FinitePoly.Tiny.reduce_kernel
#check @Ruler170.FinitePoly.Tiny.reduce_tail
#print axioms Ruler170.FinitePoly.Tiny.reduce_norm
#print axioms Ruler170.FinitePoly.Tiny.reduce_fourth
#print axioms Ruler170.FinitePoly.Tiny.reduce_kernel
#print axioms Ruler170.FinitePoly.Tiny.reduce_tail
