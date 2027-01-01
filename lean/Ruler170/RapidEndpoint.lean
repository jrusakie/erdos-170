module

public import Ruler170.RapidFit

/-!
# A rational endpoint on the correct side

The trisection already used for the series brackets the true boundary
even when the two rational masses agree. Take the right endpoint, so
the jump of the adjoint can be charged only on the omitted interval.
-/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid.Construct
open Stationary Exact Enclose

def system : Exact.System := Exact.System.prepare Short.seed

theorem prepared : system.Correct Short.seed :=
  Exact.System.correct verified_residuals.narrow.mesh

def right (k : ℕ) : ℚ := Exact.center system Short.seed (2*k) + Exact.radius (2*k)

theorem bracket {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (j : ℕ) :
    let c : ℝ := Exact.center system Short.seed j
    |b-c| ≤ Rate.halfWidth j ∧ |c-b₀| + Rate.halfWidth j ≤ Rate.halfWidth 0 := by
  let T := verified_residuals.narrow
  let A := T.toTables.arc
  have every (s : ℝ) : ∃ u g, s ∈ axis → Candidate u s g := by
    by_cases H : s ∈ axis
    · obtain ⟨u,g,C,_⟩ := A.dual.base.existence H
      exact ⟨u,g,fun _ ↦ C⟩
    exact ⟨0,fun _ ↦ 0,fun e ↦ (H e).elim⟩
  choose U G P using every
  let m s := 10*mass (U s) (G s)
  have sides : Rate.Separated m b (b₀-Rate.halfWidth 0) (b₀+Rate.halfWidth 0) := by
    intro x y hx hxy hy
    exact A.sides S (P x (narrow (abs_le.mpr ⟨by linarith, by linarith⟩)))
      (P y (narrow (abs_le.mpr ⟨by linarith, by linarith⟩))) hxy
  have init : |b-b₀| ≤ Rate.halfWidth 0 := by
    obtain ⟨l,u,_⟩ := (A.locate S).2.2
    rw [Rate.halfWidth,pow_zero,mul_one,abs_le]
    constructor <;> linarith only [l,u]
  have ok : ∀ s, |s-b₀| ≤ Rate.halfWidth 0 →
      Rate.Accurate m (scaled (Series.massAt Short.seed.val)) s := by
    intro s hs k
    obtain ⟨u,g,R,hu⟩ := T.evaluator s hs k
    have H := R.mass_error A.dual.base (P s R.loc)
    unfold scaled m
    rw [hu,abs_le]
    have p : 0 < (1/2:ℝ)^k := by positivity
    constructor <;> linarith only [abs_le.mp H,p]
  dsimp only
  rw [Exact.center_val prepared]
  exact Rate.bracket sides ok init j

theorem right_bounds {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (k : ℕ) :
    b ≤ (right k:ℝ) ∧ (right k:ℝ)-b ≤ 0.000002*(1/2:ℝ)^k ∧
    |(right k:ℝ)-b₀| ≤ Rate.halfWidth 0 := by
  have hw : Rate.halfWidth (2*k) ≤ 0.000001*(1/2:ℝ)^k := by
    rw [Rate.halfWidth,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      (by norm_num)
  have pos : 0 ≤ Rate.halfWidth (2*k) := by unfold Rate.halfWidth; positivity
  obtain ⟨H,C⟩ := bracket S (2*k)
  rw [right,Rat.cast_add,Exact.radius_val]
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [abs_le.mp H,abs_le.mp (le_sub_iff_add_le.mpr C),hw,pos]

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.right_bounds
