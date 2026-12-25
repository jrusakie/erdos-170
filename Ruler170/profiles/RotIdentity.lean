module

public import Profiles.Rotation
public import Profiles.ScaleAngle

/-! # Exact meaning of the three integer computations -/
@[expose] public section
open Real Finset
namespace Ruler170.Example.Rotation

noncomputable def u (k : ℕ) : ℝ := P k / (L:ℝ)
noncomputable def τ (k : ℕ) : ℝ := 2 * arctan (u k)
noncomputable def t (k : ℕ) : ℝ := 256 * τ k

theorem d_pos (k : ℕ) : (0:ℝ) < D k := by
  unfold D L
  push_cast
  positivity

theorem c_form (k : ℕ) : (C k:ℝ) = D k * cos (τ k) := by
  rw [τ,cos_two_mul,cos_sq_arctan]
  unfold C D u L
  push_cast
  field_simp
  ring

theorem s_form (k : ℕ) : (S k:ℝ) = D k * sin (τ k) := by
  rw [τ,sin_two_mul,sin_arctan,cos_arctan]
  have h : (0:ℝ) < 1+(u k)^2 := by positivity
  rw [mul_assoc (2:ℝ),div_mul_div_comm,←sq,Real.sq_sqrt h.le]
  unfold S D u L
  push_cast
  field_simp
  ring

noncomputable def rise (k i : ℕ) : ℝ :=
  sin (((i:ℝ)+1)*τ k) - sin ((i:ℝ)*τ k)
noncomputable def quadrature (k n : ℕ) : ℝ := ∑ i ∈ range n, (v i:ℝ) * rise k i

theorem rot_id (k n : ℕ) :
    ((rot k n).1:ℝ) = (D k:ℝ)^n * cos (n*τ k) ∧
    ((rot k n).2.1:ℝ) = (D k:ℝ)^n * sin (n*τ k) ∧
    ((rot k n).2.2:ℝ) = (D k:ℝ)^n * quadrature k n := by
  induction n with
  | zero => simp [rot_zero,quadrature]
  | succ i ih =>
    have hq : quadrature k (i+1) = quadrature k i + v i * rise k i := sum_range_succ _ _
    rw [rot_succ]
    simp only [step,strictInt_eq,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
      ih.1,ih.2.1,ih.2.2,c_form,s_form,hq,rise,pow_succ,Nat.cast_succ,add_mul,one_mul,
      cos_add,sin_add]
    constructor
    · ring
    constructor <;> ring

theorem certified {k : ℕ} {h : ℤ} (hc : checkRow k 256 h) :
    (h:ℝ)*k ≤ 10*quadrature k 256 ∧
    10*quadrature k 256 < ((h:ℝ)+1)*k := by
  have hd : 0 < (D k:ℝ)^256 := pow_pos (d_pos k) _
  have hh : (h:ℝ)*k*(D k:ℝ)^256 ≤ 10*((rot k 256).2.2:ℝ) ∧
      10*((rot k 256).2.2:ℝ) < ((h:ℝ)+1)*k*(D k:ℝ)^256 := by
    exact_mod_cast hc
  rw [(rot_id k 256).2.2,mul_comm ((D k:ℝ)^256) _,←mul_assoc] at hh
  exact ⟨le_of_mul_le_mul_right hh.1 hd,lt_of_mul_lt_mul_right hh.2 hd.le⟩

private theorem atan_lower (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1) :
    x*(1-x^2/2) ≤ arctan x := by
  apply le_trans _ (sin_le (arctan_nonneg.mpr hx))
  rw [sin_arctan,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_of_le_one_right hx
  have hh := Real.sqrt_le_iff.mpr (show 0 ≤ 1+x^2/2 ∧ 1+x^2 ≤ (1+x^2/2)^2 from
    ⟨by positivity,by nlinarith [sq_nonneg (x^2)]⟩)
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-x^2/2 by nlinarith),sq_nonneg (x^2)]

theorem t_window {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ 3) :
    4492/1000 * (k:ℝ) ≤ t k ∧ t k ≤ 4494/1000 * (k:ℝ) := by
  have hw : u k = 2247 * (k:ℝ) / 256000 := by unfold u P L; push_cast; rfl
  have hp : 0 ≤ u k := by rw [hw]; positivity
  have hu : u k ≤ 1 := by rw [hw]; linarith [show (k:ℝ) ≤ 3 by exact_mod_cast h₂]
  have ha := atan_lower _ hp hu
  have hb := arctan_le_self hp
  unfold t τ
  rw [hw] at ha hb ⊢
  interval_cases k <;> norm_num at ha hb ⊢ <;> constructor <;> linarith
end Ruler170.Example.Rotation
#print axioms Ruler170.Example.Rotation.certified
