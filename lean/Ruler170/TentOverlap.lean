module

public import Ruler170.Cumulative

/-!
# The overlap of interpolated windows

Move a window between two adjacent integer positions by linear
interpolation. Away from the central lag the four possible signed
offsets have one sign. At the central lag each is at most one in
absolute value. This accounts for a loss of only one unit of area
at the top of the triangular lower bound.
-/

@[expose] public section
open Finset
noncomputable section

namespace Ruler170.Balanced

def mix (p u v : ℝ) := (1-p)*u + p*v
def blend (p q u v w z : ℝ) := mix p (mix q u v) (mix q w z)

theorem mix_mono {p u v w z : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (a : u ≤ w) (b : v ≤ z) :
    mix p u v ≤ mix p w z := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left b hp.1)

theorem mix_same (p x : ℝ) : mix p x x = x := by unfold mix; ring

def interp (t a : ℕ) (p : ℝ) (i : ℕ) := mix p (bar t a i) (bar t (a+1) i)
def tent (t : ℕ) (x : ℝ) := max 0 ((t:ℝ) - max 1 |x|)

def overlap (s t d a b : ℕ) :=
  ∑ i ∈ range (s+t-d), bar t a i * bar t b (i+d)

theorem rectangle {s a b : ℕ} (hb : b ≤ s) (t d : ℕ) :
    (t:ℝ) - |(b:ℝ)-a-d| ≤ overlap s t d a b := by
  have E : overlap s t d a b =
      ((min (a+t) (b+t-d) - max a (b-d) : ℕ):ℝ) := by
    have H : (range (s+t-d)).filter (fun i =>
        (a ≤ i ∧ i < a+t) ∧ (b ≤ i+d ∧ i+d < b+t)) =
        Ico (max a (b-d)) (min (a+t) (b+t-d)) := by
      ext i
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    unfold overlap
    have w (i : ℕ) : bar t a i * bar t b (i+d) =
        if (a ≤ i ∧ i < a+t) ∧ (b ≤ i+d ∧ i+d < b+t) then (1:ℝ) else 0 := by
      unfold bar
      split_ifs <;> norm_num <;> omega
    simp only [w,sum_boole,H,Nat.card_Ico]
  rw [E]
  let r := min (a+t) (b+t-d) - max a (b-d)
  rcases le_total b (a+d) with h|h
  · have u : (b:ℝ) ≤ a+d := by exact_mod_cast h
    have v : (t:ℝ)+b ≤ (r:ℝ)+a+d := by
      exact_mod_cast (show t+b ≤ r+a+d by unfold r; omega)
    rw [abs_of_nonpos (by linarith only [u])]
    change _ ≤ (r:ℝ)
    linarith only [v]
  have u : (a:ℝ)+d ≤ b := by exact_mod_cast h
  have v : (t:ℝ)+a+d ≤ (r:ℝ)+b := by
    exact_mod_cast (show t+a+d ≤ r+b by unfold r; omega)
  rw [abs_of_nonneg (by linarith only [u])]
  change _ ≤ (r:ℝ)
  linarith only [v]

private theorem tangent (a b d : ℕ) (D : ℝ) :
    ∃ σ : ℝ, ∀ i j : ℕ, a ≤ i → i ≤ a+1 → b ≤ j → j ≤ b+1 →
    |(j:ℝ)-i-d| ≤ max 1 |D| + σ*((j:ℝ)-i-d-D) := by
  rcases lt_trichotomy b (a+d) with h|h|h
  · refine ⟨-1,fun i j hi hi' hj hj' => ?_⟩
    have e : (j:ℝ) ≤ i+d := by exact_mod_cast (show j ≤ i+d by omega)
    rw [abs_of_nonpos (by linarith only [e])]
    linarith only [(neg_le_abs D).trans (le_max_right (1:ℝ) |D|)]
  · refine ⟨0,fun i j hi hi' hj hj' => ?_⟩
    rw [zero_mul,add_zero]
    have f : (j:ℝ) ≤ i+d+1 := by exact_mod_cast (show j ≤ i+d+1 by omega)
    have g : (i:ℝ)+d ≤ j+1 := by exact_mod_cast (show i+d ≤ j+1 by omega)
    apply le_trans _ (le_max_left 1 |D|)
    apply abs_le.mpr
    constructor <;> linarith only [f,g]
  refine ⟨1,fun i j hi hi' hj hj' => ?_⟩
  have e : (i:ℝ)+d ≤ j := by exact_mod_cast (show i+d ≤ j by omega)
  rw [abs_of_nonneg (by linarith only [e])]
  linarith only [(le_abs_self D).trans (le_max_right (1:ℝ) |D|)]

private theorem split_sum (s t d a b : ℕ) (p q : ℝ) :
    ∑ i ∈ range (s+t-d), interp t a p i * interp t b q (i+d) =
    blend p q (overlap s t d a b) (overlap s t d a (b+1))
      (overlap s t d (a+1) b) (overlap s t d (a+1) (b+1)) := by
  simp only [overlap,blend,mix,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold interp mix
  ring

theorem interpolated {s a b : ℕ} (hb : b+1 ≤ s) (t d : ℕ)
    {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    tent t ((b+q)-(a+p)-d) ≤
    ∑ i ∈ range (s+t-d), interp t a p i * interp t b q (i+d) := by
  apply max_le
  · have H (j i : ℕ) (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : 0 ≤ interp t j w i := by
      rw [← mix_same w 0]
      exact mix_mono hw (bar_zero ..) (bar_zero ..)
    exact sum_nonneg (fun _ _ => mul_nonneg (H _ _ p hp) (H _ _ q hq))
  let D := ((b:ℝ)+q)-(a+p)-d
  obtain ⟨σ,H⟩ := tangent a b d D
  let L (i j : ℕ) := (t:ℝ) - (max 1 |D| + σ*((j:ℝ)-i-d-D))
  have J (i j : ℕ) (h : a ≤ i) (h' : i ≤ a+1) (k : b ≤ j) (k' : j ≤ b+1) :
      L i j ≤ overlap s t d i j :=
    (sub_le_sub_left (H i j h h' k k') _).trans (rectangle (a := i) (k'.trans hb) t d)
  rw [split_sum]
  calc
    _ = blend p q (L a b) (L a (b+1)) (L (a+1) b) (L (a+1) (b+1)) := by
      dsimp only [blend,mix,L,D]
      push_cast
      ring
    _ ≤ _ := mix_mono hp
      (mix_mono hq (J _ _ (by omega) (by omega) (by omega) (by omega))
        (J _ _ (by omega) (by omega) (by omega) (by omega)))
      (mix_mono hq (J _ _ (by omega) (by omega) (by omega) (by omega))
        (J _ _ (by omega) (by omega) (by omega) (by omega)))

end Ruler170.Balanced
#print axioms Ruler170.Balanced.interpolated
