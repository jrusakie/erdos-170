module

public import Ruler170.TreeEvenBound

/-!
# Fixed point duplication for one minus cosine

All operations on the approximant use natural numbers. The proof
includes the range needed at every subtraction and every rounding.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.CosInt

def S : ℕ := 10^24
def step (w : ℕ) : ℕ := 2*w*(2*S-w)/S

def iterate : ℕ → ℕ → ℕ
  | 0, w => w
  | n+1, w => step (iterate n w)

noncomputable section

def val (w : ℕ) : ℝ := (w:ℝ)/S
def curve (y : ℝ) : ℝ := 2*y*(2-y)

theorem pos : (0:ℝ) < S := by unfold S; positivity

theorem division {n d : ℕ} (h : 0 < d) :
    val (n/d) ≤ (n:ℝ)/((d:ℝ)*S) ∧ (n:ℝ)/((d:ℝ)*S) ≤ val (n/d) + 1/(S:ℝ) := by
  have hs := pos
  have hd : (0:ℝ) < d := by exact_mod_cast h
  have lo : ((n/d:ℕ):ℝ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hi : (n:ℝ) ≤ ((n/d:ℕ):ℝ)*d+d := by
    have q := Nat.mod_add_div n d
    rw [mul_comm d] at q
    have r := Nat.mod_lt n h
    exact_mod_cast (show n ≤ n/d*d+d by omega)
  unfold val
  constructor
  · field_simp
    linarith only [lo]
  field_simp
  linarith only [hi]

theorem val_range {w : ℕ} (h : w ≤ 2*S) : val w ∈ Icc (0:ℝ) 2 := by
  have hs := pos
  exact ⟨by unfold val; positivity,(div_le_iff₀ hs).mpr (by exact_mod_cast h)⟩

theorem step_error {w : ℕ} (h : w ≤ 2*S) :
    step w ≤ 2*S ∧ |val (step w) - curve (val w)| ≤ 1/(S:ℝ) := by
  have hs := pos
  have e := division (n := 2*w*(2*S-w)) (d := S) (by unfold S; positivity)
  have f : ((2*w*(2*S-w):ℕ):ℝ)/((S:ℝ)*S) = curve (val w) := by
    rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    unfold curve val
    field_simp
  rw [f] at e
  constructor
  · have u : curve (val w) ≤ 2 := by
      unfold curve
      nlinarith only [sq_nonneg (val w - 1)]
    have r : val (step w) ≤ 2 := e.1.trans u
    exact_mod_cast (div_le_iff₀ hs).mp r
  unfold step
  exact abs_le.mpr ⟨by linarith only [e.2],by linarith only [e.1,show 0 ≤ 1/(S:ℝ) by positivity]⟩

theorem curve_error {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 2) :
    |curve a - curve b| ≤ 4 * |a-b| := by
  have h : |2-a-b| ≤ 2 := abs_le.mpr
    ⟨by linarith only [ha.2,hb.2],by linarith only [ha.1,hb.1]⟩
  rw [show curve a - curve b = 2*(a-b)*(2-a-b) by unfold curve; ring,
    abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*|a-b|)).trans_eq (by ring)

theorem duplicate (x : ℝ) : curve (1 - cos x) = 1 - cos (2*x) := by
  rw [cos_two_mul]
  unfold curve
  ring

theorem iterate_error {w : ℕ} {x E : ℝ} (hw : w ≤ 2*S)
    (e : |val w - (1-cos x)| ≤ E) (n : ℕ) :
    iterate n w ≤ 2*S ∧
    |val (iterate n w) - (1-cos ((2:ℝ)^n*x))| ≤ 4^n*(E + 1/S) - 1/S := by
  induction n with
  | zero => simpa [iterate] using And.intro hw e
  | succ n ih =>
    obtain ⟨r,h⟩ := step_error ih.1
    have hcos : 1-cos ((2:ℝ)^n*x) ∈ Icc (0:ℝ) 2 :=
      ⟨sub_nonneg.mpr (cos_le_one _),by linarith only [neg_one_le_cos ((2:ℝ)^n*x)]⟩
    have g := (curve_error (val_range ih.1) hcos).trans
      (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
    rw [iterate,pow_succ',mul_assoc,← duplicate]
    refine ⟨r,?_⟩
    refine (abs_sub_le _ (curve (val (iterate n w))) _).trans ?_
    rw [pow_succ']
    linarith only [h,g,show 0 ≤ 1/(S:ℝ) by have := pos; positivity]

end
end Ruler170.Branches.Trees.CosInt

open Ruler170.Branches.Trees.CosInt
#check @iterate_error
#print axioms division
#print axioms step_error
#print axioms iterate_error
