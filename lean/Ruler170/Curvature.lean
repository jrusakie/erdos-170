module

public import Ruler170.Slope

/-!
# A uniform lower bound for the quadratic term

The comparison with the trial tangent is homogeneous. In particular no
division or choice on a set where an atom difference vanishes is necessary.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

def form (w f : ℝ → ℝ) : ℝ := pair w f + triple w f f
def remainder (w : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  -(x*pair w f + triple w f f)

variable {a b s r l x : ℝ} {w h p v f g : ℝ → ℝ}

theorem size_smul (x : ℝ) (f : ℝ → ℝ) : size (x • f) = |x| * size f := by
  unfold size
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,integral_const_mul]

theorem triple_smul (w f : ℝ → ℝ) (x : ℝ) :
    triple w (x • f) (x • f) = x^2 * triple w f f := by
  have E : corr (x • f) (x • f) = x^2 • corr f f := by
    funext t
    unfold corr
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext u
    ring
  rw [triple,E,pair_smul]
  rfl

theorem triple_expand (hw : Piece s w) (hf : Piece r f) (hg : Piece r g) :
    triple w (f+g) (f+g) = triple w f f + triple w f g + triple w g f + triple w g g := by
  have E : corr (f+g) (f+g) = corr f f + corr f g + corr g f + corr g g := by
    funext t
    exact hf.expansion hg t
  have H := hw.triple_int hf hf
  have J := hw.triple_int hf hg
  have K := hw.triple_int hg hf
  have L := hw.triple_int hg hg
  have A : Integrable (fun t ↦ w t * (corr f f + corr f g) t) := by
    simp only [Pi.add_apply, mul_add]
    exact H.add J
  have B : Integrable (fun t ↦ w t * (corr f f + corr f g + corr g f) t) := by
    simp only [Pi.add_apply,mul_add]
    exact (H.add J).add K
  rw [triple,E,pair_add B L,pair_add A K,pair_add H J]
  rfl

/-- A single integral and a single numerical test on the trial functions. -/
structure Arc (h v p : ℝ → ℝ) : Prop where
  dual : Multipliers h v
  slope : Responses h p
  test : 2.301 ≤ -form v p

namespace Arc
variable (data : Arc h v p)
include data

theorem form_bound (A : Candidate a s f) (d : Adjoint a s f w) :
    1.519 ≤ -form w p ∧ |form w p| ≤ 8 := by
  have hw := axis_left A.start d.piece
  have hv := axis_left centre_mem data.dual.piece
  have hp := data.slope.trial.piece
  obtain ⟨_,bd,E⟩ := data.dual.comparison A d
  have H (t : ℝ) : |corr p p t| ≤ 2.43*5.3 :=
    (hp.corr_size data.slope.trial.height hp.integrable t).trans
      (mul_le_mul_of_nonneg_right data.slope.trial.area (by norm_num))
  have L := pair_left (hw.sub hv).integrable data.slope.trial.height
  have M := pair_left (hw.sub hv).integrable H
  have eq (z : ℝ → ℝ) (hi : Integrable (fun t ↦ w t*z t)) (hj : Integrable (fun t ↦ v t*z t)) :
      pair (w-v) z = pair w z - pair v z := by
    unfold pair
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub hi hj]
  rw [eq p (hw.pair_int hp.integrable) (hv.pair_int hp.integrable)] at L
  rw [eq _ (hw.triple_int hp hp) (hv.triple_int hp hp)] at M
  have V := data.test
  have small := (pair_right hp.integrable bd).trans
    (mul_le_mul_of_nonneg_left data.slope.trial.area (by norm_num))
  have T := d.piece.mixed A.start_pos bd hp hp
  have sq := pow_le_pow_left₀ (size_nonneg p) data.slope.trial.area 2
  unfold form triple at V ⊢
  unfold triple at T
  constructor
  · linarith only [V,(abs_le.mp L).2,(abs_le.mp M).2,E]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp T,abs_le.mp small,sq]

theorem lower (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    0.45*(b-a)^2 ≤ remainder w (b-a) (g-f) ∧
    remainder w (b-a) (g-f) ≤ 10*(b-a)^2 := by
  let z := b-a
  let E := (g-f)-z • p
  have hp := (axis_left centre_mem data.slope.trial.piece).smul z
  have he : Piece 0.160103 E := ((axis_left B.start B.piece).sub (axis_left A.start A.piece)).sub hp
  have hw := d.piece
  have W := (data.dual.comparison A d).2.1
  have err : size E ≤ 0.222 * |z| := (data.slope.both A B).2.2.2
  have S : size (z • p) ≤ |z| * 2.43 := by
    rw [size_smul]
    exact mul_le_mul_of_nonneg_left data.slope.trial.area (abs_nonneg _)
  have L : |z * pair w E| ≤ |z| * (1.35 * (0.222 * |z|)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((pair_right he.integrable W).trans
      (mul_le_mul_of_nonneg_left err (by norm_num))) (abs_nonneg _)
  have M := (hw.mixed A.start_pos W hp he).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul S err (size_nonneg _) (by positivity)) (by norm_num))
  have Q := (hw.mixed A.start_pos W he he).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul err err (size_nonneg _) (by positivity)) (by norm_num))
  have K := data.form_bound A d
  have P₁ := mul_le_mul_of_nonneg_left K.1 (sq_nonneg z)
  have P₂ := mul_le_mul_of_nonneg_left (abs_le.mp K.2).1 (sq_nonneg z)
  have id : remainder w z (g-f) =
      -(z^2*form w p + z*pair w E + (triple w (z • p) E + triple w E (z • p)) +
        triple w E E) := by
    have H : g-f = z • p + E := by unfold E; abel
    unfold remainder form
    rw [H,pair_add (hw.pair_int hp.integrable) (hw.pair_int he.integrable),
      pair_smul,triple_expand hw hp he,triple_smul]
    ring
  change 0.45*z^2 ≤ remainder w z (g-f) ∧ remainder w z (g-f) ≤ 10*z^2
  rw [id]
  have Z : |z| * |z| = z^2 := by rw [← sq, sq_abs]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp M,abs_le.mp Q,P₁,P₂,Z,sq_nonneg z]

end Arc
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Arc.lower
