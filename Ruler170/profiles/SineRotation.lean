module

public import Profiles.RotIdentity

/-! # The same rational rotation, started at −i to integrate a sine -/
@[expose] public section
open Real Finset
namespace Ruler170.Example.Rotation

def rotS (n : ℕ) : Triple :=
  Nat.rec (motive:=fun _ ↦ Triple) (0,-1,0) (step 1) n

noncomputable def dropCos (i : ℕ) : ℝ :=
  cos ((i:ℝ)*τ 1) - cos (((i:ℝ)+1)*τ 1)
noncomputable def sineSum (n : ℕ) : ℝ := ∑ i ∈ range n, (v i:ℝ) * dropCos i

theorem rotS_zero : rotS 0 = (0,-1,0) := rfl
theorem rotS_succ (i : ℕ) : rotS (i+1) = step 1 i (rotS i) := rfl

theorem rotS_id (n : ℕ) :
    ((rotS n).1:ℝ) = (D 1:ℝ)^n * sin (n*τ 1) ∧
    ((rotS n).2.1:ℝ) = -((D 1:ℝ)^n * cos (n*τ 1)) ∧
    ((rotS n).2.2:ℝ) = (D 1:ℝ)^n * sineSum n := by
  induction n with
  | zero => simp [rotS_zero,sineSum]
  | succ i ih =>
    have hq : sineSum (i+1) = sineSum i + v i * dropCos i := sum_range_succ _ _
    rw [rotS_succ]
    simp only [step,strictInt_eq,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
      ih.1,ih.2.1,ih.2.2,c_form,s_form,hq,dropCos,pow_succ,Nat.cast_succ,add_mul,one_mul,
      cos_add,sin_add]
    constructor
    · ring
    constructor <;> ring

set_option maxRecDepth 8192 in
theorem rowSin : 31265*D 1^256 ≤ 10*(rotS 256).2.2 ∧
    10*(rotS 256).2.2 < 31266*D 1^256 := by decide +kernel

theorem certified_sine : 31265 ≤ 10*sineSum 256 ∧ 10*sineSum 256 < 31266 := by
  have hd : 0 < (D 1:ℝ)^256 := pow_pos (d_pos 1) _
  have hh : 31265*(D 1:ℝ)^256 ≤ 10*((rotS 256).2.2:ℝ) ∧
      10*((rotS 256).2.2:ℝ) < 31266*(D 1:ℝ)^256 := by
    exact_mod_cast rowSin
  rw [(rotS_id 256).2.2,mul_comm ((D 1:ℝ)^256) _,←mul_assoc] at hh
  exact ⟨le_of_mul_le_mul_right hh.1 hd,lt_of_mul_lt_mul_right hh.2 hd.le⟩

end Ruler170.Example.Rotation
#print axioms Ruler170.Example.Rotation.certified_sine
