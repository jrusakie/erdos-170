module

public import Ruler170.Approximation

/-!
# An exact quadratic error estimate for the corrected mass

Both residuals involving the two integral operators enter the proof. Only a
trial density and a trial multiplier are needed at the requested precision.
The size of the error holds for every point passing the tests.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

def corrected (u : ℝ) (g q : ℝ → ℝ) : ℝ :=
  mass u g - ∫ t, slackD u g q t

variable {a b s r u e : ℝ} {w h p v f g q : ℝ → ℝ}

/-- The trial functions need not satisfy any boundary or stationarity identity. -/
theorem correction_identity (A : Candidate a s f) (hg : Piece s g) (hq : Piece s q) (u : ℝ) :
    mass a f - corrected u g q =
      (a-u)*defect g q - pair (f-g) (fun t ↦ adj u g q t-1) -
      (a-u)*pair q (f-g) - triple q (f-g) (f-g) := by
  let D := f-g
  let z := a-u
  have hd := A.piece.sub hg
  have E (t : ℝ) : slackD u g q t =
      -((q t*linear u g D t + z*(q t*g t)) + (z*(q t*D t) + q t*corr D D t)) := by
    by_cases ht : t ∈ Icc s 1
    · have h₁ := hg.expansion hd t
      rw [add_sub_cancel] at h₁
      change phi f t = phi g t + corr g D t + corr D g t + corr D D t at h₁
      rw [slackD,linear,← A.eqn t ht,h₁,show f t = g t+D t from (add_sub_cancel _ _).symm]
      unfold z
      ring
    · simp [slackD,hq.off t ht]
  have i₁ := hq.linear_int hg hd u
  have i₂ := (hq.pair_int hg.integrable).const_mul z
  have i₃ := (hq.pair_int hd.integrable).const_mul z
  have i₄ := hq.triple_int hd hd
  have I : Integrable (fun t ↦ q t*linear u g D t + z*(q t*g t)) := i₁.add i₂
  have J : Integrable (fun t ↦ z*(q t*D t) + q t*corr D D t) := i₃.add i₄
  have R : (∫ t, slackD u g q t) =
      -(pair q (linear u g D)+z*pair q g+(z*pair q D+triple q D D)) := by
    simp_rw [E]
    rw [integral_neg,integral_add I J,integral_add i₁ i₂,integral_add i₃ i₄,
      integral_const_mul,integral_const_mul]
    rfl
  have M : pair D (fun t ↦ adj u g q t-1) = pair D (adj u g q) - ∫ t, D t := by
    unfold pair
    simp only [mul_sub,mul_one]
    exact integral_sub (hd.adj_int hq hg u) hd.integrable
  rw [hq.transpose hg hd u] at R
  rw [corrected,R,M]
  change mass a f - _ = (a-u)*(1-pair q g) - _ - _ - _
  unfold mass
  simp only [D,z,integral_sub' A.integrable hg.integrable]
  ring

namespace DualPoint
variable (trial : DualPoint u s g q e)
include trial

theorem second_order (data : Family h) (A : Candidate a s f) :
    |mass a f - corrected u g q| ≤ 160000*e^2 := by
  obtain ⟨lx,lf⟩ := trial.toApproximation.near data A
  have he := trial.error_nonneg
  have D := A.piece.sub trial.piece
  have area := D.size_le A.start (by positivity) lf
  have mag := size_nonneg (f-g)
  have L : |(a-u)*defect g q| ≤ (300*e)*e := by
    rw [abs_mul]
    exact mul_le_mul lx trial.moment (abs_nonneg _) (by positivity)
  have M := (D.pair_bound (f := fun t ↦ adj u g q t - 1) trial.transpose he).trans
    (mul_le_mul_of_nonneg_right area he)
  have R := (pair_right (w := q) D.integrable trial.bd).trans
    (mul_le_mul_of_nonneg_left area (by norm_num))
  have N : |(a-u)*pair q (f-g)| ≤ (300*e)*(1.4*(0.84*(300*e))) := by
    rw [abs_mul]
    exact mul_le_mul lx R (abs_nonneg _) (by positivity)
  have Q := (trial.dual.mixed (axis_pos A.start) trial.bd D D).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul area area mag (by positivity)) (by norm_num))
  rw [correction_identity A trial.piece trial.dual,abs_le]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp M,abs_le.mp N,abs_le.mp Q,sq_nonneg e]

theorem near_root (data : Arc h v p) (S : Solution b r f w) :
    |b-u| ≤ 10300*e ∧ |r-s| ≤ 30000*e ∧
    |mass b f - corrected u g q| ≤ 46000000*e^2 := by
  obtain ⟨a,F,A,_⟩ := data.dual.base.existence trial.loc
  obtain ⟨z,d⟩ := (data.dual.exists_unique A).exists
  have ha := (trial.toApproximation.near data.dual.base A).1
  have H := (trial.near data.dual A d).2
  have hx : |b-a| ≤ 10000*e := by
    obtain ⟨L,U⟩ := abs_le.mp H
    rcases le_total r s with h₁|h₂
    · have K := (data.change_defect S.1 A S.2.1 d h₁).1
      have l := (data.slope.ordered S.1 A h₁).1
      rw [abs_of_nonneg (by linarith only [l,h₁] : 0 ≤ b-a)]
      linarith only [K,L,S.2.2]
    · have K := (data.change_defect A S.1 d S.2.1 h₂).1
      have l := (data.slope.ordered A S.1 h₂).1
      rw [abs_of_nonpos (by linarith only [l,h₂] : b-a ≤ 0)]
      linarith only [K,U,S.2.2]
  have hy := (data.slope.both A S.1).1
  refine ⟨by linarith only [abs_sub_le b a u,ha,hx],by linarith only [hy,hx],?_⟩
  have hm := trial.second_order data.dual.base A
  have lower := (data.support A S.1 d).1
  have upper := data.strong S A
  have T := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs] at T
  rw [abs_le]
  constructor
  · linarith only [lower,T,sq_nonneg (0.9*(b-a)+defect F z), (abs_le.mp hm).1,sq_nonneg e]
  · linarith only [upper,sq_nonneg (a-b),(abs_le.mp hm).2,sq_nonneg e]

end DualPoint
end Ruler170.Stationary
#print axioms Ruler170.Stationary.correction_identity
#print axioms Ruler170.Stationary.DualPoint.near_root
