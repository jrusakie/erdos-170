module

public import Ruler170.FocusSelection

/-! El defecto de la pareja de ensayo se estima haciendo actuar el
residuo de la adjunta sobre la tangente ya verificada. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Rapid
open Stationary Enclose Exact.Short

theorem moment_test {g q p : ℝ → ℝ} (hg : Piece b₀ g) (hq : Piece b₀ q)
    (Q : ∀ t, |q t| ≤ 1.3) (T : Tangent g p)
    (r : ∀ t ∈ Icc b₀ 1, |adj a₀ g q t - 1| ≤ 1e-32) :
    |defect g q| ≤ 2.44e-32 := by
  have E := hq.pair_bound (f := linear a₀ g p + g) T.residual (by norm_num)
  rw [pair_add (hq.linear_int hg T.piece a₀) (hq.pair_int hg.integrable),
    hq.transpose hg T.piece a₀] at E
  have D := T.piece.pair_bound (f := fun t ↦ adj a₀ g q t - 1) r (by norm_num)
  have H : pair p (fun t ↦ adj a₀ g q t - 1) =
      pair p (adj a₀ g q) - ∫ t, p t := by
    unfold pair
    simp only [mul_sub,mul_one]
    exact integral_sub (T.piece.adj_int hq hg a₀) T.piece.integrable
  rw [H] at D
  have S := hq.size_le centre_mem (by norm_num) Q
  change |1 - pair q g| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp E,abs_le.mp D,abs_le.mp T.integral,T.area,S]

theorem center_test {g q p : ℝ → ℝ} (P : Arc g q p)
    (r : ∀ t ∈ Icc b₀ 1, |adj a₀ g q t - 1| ≤ 1e-32)
    {a : ℝ} {f : ℝ → ℝ} (A : Candidate a b₀ f) :
    |mass a f - corrected a₀ g q| ≤ 3.52e-75 := by
  have hg := P.dual.base.central.fine.base
  have hq := P.dual.piece
  have Q := P.dual.height
  have T := moment_test hg hq Q P.slope.trial r
  obtain ⟨ha,hf,_⟩ := P.dual.base.central.error A
  have D := A.piece.sub hg
  have area := D.size_le A.start (C := 3.22e-43) (by norm_num) hf
  have mag := size_nonneg (f-g)
  have L : |(a-a₀)*defect g q| ≤ 3.34e-44 * 2.44e-32 := by
    rw [abs_mul]
    exact mul_le_mul ha T (abs_nonneg _) (by norm_num)
  have M := (D.pair_bound (f := fun t ↦ adj a₀ g q t - 1) r (by norm_num)).trans
    (mul_le_mul_of_nonneg_right area (by norm_num))
  have U := (pair_right (w := q) D.integrable Q).trans
    (mul_le_mul_of_nonneg_left area (by norm_num))
  have N : |(a-a₀)*pair q (f-g)| ≤ 3.34e-44 * (1.3*(0.84*3.22e-43)) := by
    rw [abs_mul]
    exact mul_le_mul ha U (abs_nonneg _) (by norm_num)
  have V := (hq.mixed (axis_pos A.start) Q D D).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul area area mag (by norm_num)) (by norm_num))
  rw [correction_identity A hg hq,abs_le]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp M,abs_le.mp N,abs_le.mp V]

theorem center_close {g q p : ℝ → ℝ} (P : Arc g q p)
    (r : ∀ t ∈ Icc b₀ 1, |adj a₀ g q t - 1| ≤ 1e-32)
    {u b : ℝ} {h w : ℝ → ℝ} (S : Solution u b h w) :
    |corrected a₀ g q - mass u h| ≤ 3.53e-75 := by
  obtain ⟨a,f,A,_⟩ := P.dual.base.existence centre_mem
  obtain ⟨v,d⟩ := (P.dual.exists_unique A).exists
  have H := center_test P r A
  have L := (P.support A S.1 d).1
  have U := P.strong S A
  have J : |defect f v| ≤ 7.06e-40 := by
    obtain ⟨i,j⟩ := P.central_sign A d
    exact abs_le.mpr ⟨i,by linarith only [j]⟩
  have R := pow_le_pow_left₀ (abs_nonneg _) J 2
  rw [sq_abs] at R
  rw [abs_le]
  constructor
  · linarith only [U,(abs_le.mp H).2,sq_nonneg (a-u)]
  · linarith only [L,R,(abs_le.mp H).1,sq_nonneg (0.9*(u-a)+defect f v)]

theorem trial_close :
    |corrected a₀ seed.val dual.val - answer| ≤ 3.53e-75 := by
  obtain ⟨a,b,h,w,S,m⟩ := Exact.Short.selected
  rw [m]
  exact center_close verified_residuals.narrow.toTables.arc Jets.v_transpose S

end Ruler170.Rapid
#print axioms Ruler170.Rapid.moment_test
#print axioms Ruler170.Rapid.trial_close
