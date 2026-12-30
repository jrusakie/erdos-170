module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-!
# Error propagation for the rational approximation in Section 11

The estimates on the underlying operators and the bit sizes of rational
functions are proved in the paper. These lemmas isolate the scalar majorant
and the entire trisection argument, including inexact comparisons and ties.
-/
@[expose] public section
noncomputable section

namespace Ruler170.Rate

theorem constants :
    (0.84 : ℝ) * (1.5 * 3.455 * (0.0021 + 0.000001) + 2 * 0.00008 +
        4 * 3.455 * 0.000001 + 2 * 10^(-40 : ℤ)) +
        (1.596 + 0.00008) * (0.0021 + 4 * 0.000001) + 4 * 1.596 * 0.000001 < 0.013 ∧
    (6.52 : ℝ) + 5.29 * (1 + 6.52) / 5.28 < 15 ∧
    (15 : ℝ) / (1 - 15 * 0.013) < 19 ∧
    (2.2938 : ℝ) / 1.7258^2 > 1/2 ∧
    (3.0629 + 2 * 6.52 * 4.889 * 0.000001 : ℝ) / 5.2813 < 1 ∧
    (5.282905 + 0.001564 + 2 * 6.52 * 4.889 * 0.000001 : ℝ) < 6 := by
  norm_num

/-- Uniform bound for the weighted sums of norms of the series. -/
theorem majorant {T : ℕ → ℝ} (init : T 0 = 0) (pos : ∀ k, 0 ≤ T k)
    (step : ∀ k, T (k+1) ≤ 38 * (0.000004 + 0.013 * T k + 2 * (T k)^2)) :
    ∀ k, T k ≤ 0.001 := by
  intro k
  induction k with
  | zero => rw [init]; norm_num
  | succ k ih =>
    have h := mul_self_le_mul_self (pos k) ih
    linarith only [step k, h, ih]

/-- `oracle k s` approximates the mass to the absolute precision at order `k`. -/
def Accurate (m : ℝ → ℝ) (oracle : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ k, |oracle k s - m s| ≤ 0.001 * (1/2 : ℝ)^k

/-- Consequence of the strict convexity estimate and the sign of the defect. -/
def Separated (m : ℝ → ℝ) (b lo hi : ℝ) : Prop :=
  ∀ u v, lo ≤ u → u < v → v ≤ hi →
    (b ≤ u → (v-u)^2 / 2 ≤ m v - m u) ∧ (v ≤ b → (v-u)^2 / 2 ≤ m u - m v)

def halfWidth (j : ℕ) : ℝ := 0.000001 * (2/3 : ℝ)^j

/-- The order gap depends only on the step number. -/
theorem precision (j : ℕ) :
    0.001 * (1/2 : ℝ)^(40+2*j) < (2 * halfWidth j / 3)^2 / 16 := by
  unfold halfWidth
  have ex : ((2/3 : ℝ)^j)^2 = ((2/3 : ℝ)^2)^j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [pow_add, pow_mul, div_pow (2 * _), mul_pow, mul_pow, ex]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1/2 : ℝ)^2)
    (by norm_num : (1/2 : ℝ)^2 ≤ (2/3 : ℝ)^2) j
  have hp : 0 < ((1/2 : ℝ)^2)^j := by positivity
  linarith only [h, hp]

def choose (oracle : ℕ → ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  if oracle (40+2*j) (s - halfWidth j/3) ≤ oracle (40+2*j) (s + halfWidth j/3)
  then s - halfWidth j/3 else s + halfWidth j/3

def centre (oracle : ℕ → ℝ → ℝ) (s₀ : ℝ) : ℕ → ℝ
  | 0 => s₀
  | j+1 => choose oracle j (centre oracle s₀ j)

theorem retain {u v b U V x y : ℝ} (hu : u < v)
    (hl : b ≤ u → (v-u)^2 / 2 ≤ y-x)
    (hr : v ≤ b → (v-u)^2 / 2 ≤ x-y)
    (eu : |U-x| ≤ (v-u)^2 / 16) (ev : |V-y| ≤ (v-u)^2 / 16) :
    (U ≤ V → b < v) ∧ (¬ U ≤ V → u < b) := by
  have hp := sq_pos_of_pos (sub_pos.mpr hu)
  obtain ⟨e₁,e₂⟩ := abs_le.mp eu
  obtain ⟨e₃,e₄⟩ := abs_le.mp ev
  constructor
  · intro h
    by_contra! h'
    linarith [hr h']
  · intro h
    by_contra! h'
    linarith [hl h']

theorem bracket {m : ℝ → ℝ} {oracle : ℕ → ℝ → ℝ} {b s₀ : ℝ}
    (ordered : Separated m b (s₀ - halfWidth 0) (s₀ + halfWidth 0))
    (ok : ∀ s, |s-s₀| ≤ halfWidth 0 → Accurate m oracle s)
    (start : |b-s₀| ≤ halfWidth 0) (j : ℕ) :
    |b-centre oracle s₀ j| ≤ halfWidth j ∧
    |centre oracle s₀ j-s₀| + halfWidth j ≤ halfWidth 0 := by
  induction j with
  | zero => simpa [centre] using start
  | succ j ih =>
    let s := centre oracle s₀ j
    let u := s - halfWidth j/3
    let v := s + halfWidth j/3
    have pos : 0 < halfWidth j := by unfold halfWidth; positivity
    have dist : v-u = 2 * halfWidth j/3 := by unfold u v; ring
    have uv : u < v := by linarith
    have hb := abs_le.mp (show |b-s| ≤ halfWidth j from ih.1)
    have hs := abs_le.mp (show |s-s₀| ≤ halfWidth 0 - halfWidth j by
      exact le_sub_iff_add_le.mpr ih.2)
    have hu : |u-s₀| ≤ halfWidth 0 := by rw [abs_le]; unfold u; constructor <;> linarith
    have hv : |v-s₀| ≤ halfWidth 0 := by rw [abs_le]; unfold v; constructor <;> linarith
    obtain ⟨hl,hr⟩ := ordered u v (by linarith [(abs_le.mp hu).1]) uv
      (by linarith [(abs_le.mp hv).2])
    have prec := (precision j).le
    rw [← dist] at prec
    have keep := retain uv hl hr ((ok u hu _).trans prec) ((ok v hv _).trans prec)
    have recw : halfWidth (j+1) = halfWidth j * (2/3) := by unfold halfWidth; rw [pow_succ]; ring
    rw [centre, recw, choose, ← le_sub_iff_add_le, abs_le, abs_le]
    split
    · next h =>
        have t := keep.1 h
        unfold v at t
        dsimp [s] at *
        constructor <;> constructor <;> linarith
    · next h =>
        have t := keep.2 h
        unfold u at t
        dsimp [s] at *
        constructor <;> constructor <;> linarith

/-- Output of the trisection followed by one order-`n` evaluation. -/
theorem accuracy {m : ℝ → ℝ} {oracle : ℕ → ℝ → ℝ} {b s₀ : ℝ}
    (ordered : Separated m b (s₀ - halfWidth 0) (s₀ + halfWidth 0))
    (ok : ∀ s, |s-s₀| ≤ halfWidth 0 → Accurate m oracle s)
    (start : |b-s₀| ≤ halfWidth 0)
    (lip : ∀ s, |s-s₀| ≤ halfWidth 0 → |m s - m b| ≤ 7 * |b-s|) (n : ℕ) :
    |oracle n (centre oracle s₀ (2*n)) - m b| < (1/2 : ℝ)^n := by
  obtain ⟨hb,hw⟩ := bracket ordered ok start (2*n)
  let s := centre oracle s₀ (2*n)
  have he : 0 < halfWidth (2*n) := by unfold halfWidth; positivity
  have hs : |s-s₀| ≤ halfWidth 0 := (le_add_of_nonneg_right he.le).trans hw
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2/3 : ℝ)^2)
    (by norm_num : (2/3 : ℝ)^2 ≤ 1/2) n
  unfold halfWidth at hb
  rw [pow_mul] at hb
  have ht := abs_sub_le (oracle n s) (m s) (m b)
  have hn : 0 < (1/2 : ℝ)^n := by positivity
  change |oracle n s - m b| < _
  change |b-s| ≤ _ at hb
  linarith only [hb, ht, lip s hs, ok s hs n, hp, hn]

end Ruler170.Rate
