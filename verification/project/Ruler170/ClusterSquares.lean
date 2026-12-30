module

public import Ruler170.ClusterRows

/-! # Two square completions, without optimizing over signs -/

@[expose] public section
open Real
noncomputable section

namespace Ruler170.Cluster

private theorem cost {a u l : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 0.006212)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 0.004038) (l₁ : l ≤ 0.072) :
    (l*u+3.7*a*u+24.5*a^2)^2 + 0.063032*(59*a*u^2 - 2.21*a^2) ≤
      l^2*u^2 + 0.063032*(67.5*a*u^2 - 1.54*a^2) := by
  have P : (3.7*u+24.5*a)^2 + 49*l*u ≤ 0.063032*(2.21-1.54) := by
    have e : 3.7*u+24.5*a ≤ 3.7*0.004038+24.5*0.006212 := by linarith only [a₁,u₁]
    have h := pow_le_pow_left₀ (by positivity) e 2
    linarith only [h,mul_le_mul_of_nonneg_right l₁ u₀,u₁]
  have Q : 7.4*l ≤ 0.063032*(67.5-59) := by linarith only [l₁]
  linarith only [mul_le_mul_of_nonneg_right P (sq_nonneg a),
    mul_le_mul_of_nonneg_right Q (mul_nonneg a₀ (sq_nonneg u))]

/-- Saving 0.015758 of the energy covers all three couplings. -/
theorem square {a v q j : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 0.006212)
    (v₀ : 0 ≤ v) (v₁ : v ≤ 0.0000163) (q₀ : 0 ≤ q)
    (j₀ : 0 ≤ j) (j₁ : 0.063032*j ≤ 0.072^2) :
    59*a*v-2.21*a^2+(√(0.063032*j)*√v+3.7*a*√v+24.5*a^2)*√q ≤
      0.015758*q + j*v + 740*v^2 := by
  have m : √v ≤ 0.004038 :=
    sqrt_le_iff.mpr ⟨by norm_num,v₁.trans (by norm_num)⟩
  have n : √(0.063032*j) ≤ 0.072 := sqrt_le_iff.mpr ⟨by norm_num,j₁⟩
  have E := cost a₀ a₁ (sqrt_nonneg _) m n
  rw [sq_sqrt v₀,sq_sqrt (by positivity : 0 ≤ 0.063032*j)] at E
  have F : 67.5*a*v - 1.54*a^2 ≤ 740*v^2 := by
    linarith only [sq_nonneg (3.08*a-67.5*v),sq_nonneg v]
  let R := √(0.063032*j)*√v+3.7*a*√v+24.5*a^2
  have G : 0.063032*(R*√q-0.015758*q) ≤ R^2 := by
    linarith only [sq_nonneg (R-0.031516*√q),sq_sqrt q₀]
  unfold R at G
  linarith only [E,F,G]

/-- At variance zero there is no first-order loss. -/
theorem zero_square {a q : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 0.006212) (q₀ : 0 ≤ q) :
    1.906*a^2 + 22.747*a^2*√q ≤ 2.22255*a^2 + 0.0158*q := by
  have h := pow_le_pow_left₀ a₀ a₁ 2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),
    sq_nonneg (22.747*a^2-0.0316*√q),sq_sqrt q₀,sq_nonneg a]

end Ruler170.Cluster
#print axioms Ruler170.Cluster.square
#print axioms Ruler170.Cluster.zero_square
