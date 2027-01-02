module

public import Ruler170.Hundred
public import Ruler170.Rate

/-!
# An error rule for arbitrary accuracy using only primal trial pairs

An evaluator can provide trial masses at the trisection points. The input
test requires two residuals of the first equation at the stated boundary.
No accuracy guarantee relative to an unknown mass is assumed. The factor
ten in the comparisons pays for the smaller curvature constant here.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

/-- A sufficient accuracy contract phrased entirely in observable residuals. -/
def Evaluator (oracle : ℕ → ℝ → ℝ) : Prop :=
  ∀ s, |s-b₀| ≤ Rate.halfWidth 0 → ∀ n : ℕ, ∃ u g,
    Approximation u s g (0.0000001*(1/2 : ℝ)^n) ∧ oracle n s = mass u g

def scaled (oracle : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) := 10 * oracle n s

def output (oracle : ℕ → ℝ → ℝ) (n : ℕ) :=
  oracle n (Rate.centre (scaled oracle) b₀ (2*n))

variable {a b s r : ℝ} {w h p v f g : ℝ → ℝ}

theorem narrow {s : ℝ} (hs : |s-b₀| ≤ Rate.halfWidth 0) : s ∈ axis := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  norm_num [Rate.halfWidth,b₀] at hl hu
  exact show 0.160103 ≤ s ∧ s ≤ 0.160297 from ⟨by linarith,by linarith⟩

namespace Arc
variable (data : Arc h v p)
include data

theorem sides (S : Solution a b f w) {u x : ℝ} {F : ℝ → ℝ}
    (A : Candidate u s F) (B : Candidate x r g) (hs : s < r) :
    (b ≤ s → (r-s)^2/2 ≤ 10*mass x g - 10*mass u F) ∧
    (r ≤ b → (r-s)^2/2 ≤ 10*mass u F - 10*mass x g) := by
  obtain ⟨z,d⟩ := (data.dual.exists_unique A).exists
  obtain ⟨y,e⟩ := (data.dual.exists_unique B).exists
  obtain ⟨l,_,_⟩ := data.slope.ordered A B hs.le
  have hn : 0 ≤ u-x := by linarith
  have L := pow_le_pow_left₀ (by linarith : 0 ≤ (r-s)/3) l 2
  constructor
  · intro hj
    have H := (data.secant S.1 A S.2.1 d hj).1
    have hd : defect F z ≤ 0 := by linarith only [H,hj,S.2.2]
    have K := mul_nonneg_of_nonpos_of_nonpos hd (by linarith : x-u ≤ 0)
    linarith only [K,L,(data.support A B d).1]
  · intro hj
    have H := (data.secant B S.1 e S.2.1 hj).1
    have hd : 0 ≤ defect g y := by linarith only [H,hj,S.2.2]
    have K := mul_nonneg hd hn
    linarith only [K,L,(data.support B A e).1]

theorem local_mass (S : Solution a b f w) (A : Candidate r s g) :
    0 ≤ mass r g-mass a f ∧ mass r g-mass a f ≤ 260*(s-b)^2 := by
  have hi := (data.support S.1 A S.2.1).2
  have low := data.strong S A
  have L := (data.slope.both S.1 A).2.1
  have H := pow_le_pow_left₀ (abs_nonneg _) L 2
  rw [sq_abs,sq_abs] at H
  rw [S.2.2,zero_mul] at hi
  exact ⟨by linarith only [low,sq_nonneg (r-a)], by linarith only [hi,H]⟩

theorem approximate {oracle : ℕ → ℝ → ℝ} (T : Evaluator oracle) (n : ℕ) :
    |output oracle n - number| < (1/2 : ℝ)^n := by
  obtain ⟨a,b,f,w,S,H⟩ := data.number_spec.1
  have all (s : ℝ) : ∃ u g, s ∈ axis → Candidate u s g := by
    by_cases h : s ∈ axis
    · obtain ⟨u,g,C,_⟩ := data.dual.base.existence h
      exact ⟨u,g,fun _ ↦ C⟩
    · exact ⟨0,0,fun e ↦ (h e).elim⟩
  choose U G P using all
  let m s := 10*mass (U s) (G s)
  have B : m b = 10*number := by
    obtain ⟨l,r⟩ := data.dual.base.unique (P b S.1.start) S.1
    unfold m
    rw [l,r,H]
  have A : Rate.Separated m b (b₀-Rate.halfWidth 0) (b₀+Rate.halfWidth 0) := by
    intro x y hx hxy hy
    have u := narrow (s := x) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have v := narrow (s := y) (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact data.sides S (P x u) (P y v) hxy
  have C : |b-b₀| ≤ Rate.halfWidth 0 := by
    obtain ⟨l,r,_⟩ := (data.locate S).2.2
    rw [Rate.halfWidth,pow_zero,mul_one,abs_le]
    constructor <;> linarith
  have ok : ∀ s, |s-b₀| ≤ Rate.halfWidth 0 → Rate.Accurate m (scaled oracle) s := by
    intro s hs k
    obtain ⟨u,g,R,hu⟩ := T _ hs k
    have K := R.mass_error data.dual.base (P s R.loc)
    unfold scaled m
    rw [hu,abs_le]
    have hp : 0 < (1/2:ℝ)^k := by positivity
    constructor <;> linarith only [abs_le.mp K,hp]
  have lip (s) (hs : |s-b₀| ≤ Rate.halfWidth 0) : |m s-m b| ≤ 7 * |b-s| := by
    have D := abs_sub_le b b₀ s
    rw [abs_sub_comm b₀ s] at D
    have L : |b-s| ≤ 0.000002 := by
      norm_num [Rate.halfWidth] at C hs
      linarith
    have K := mul_le_mul_of_nonneg_right L (abs_nonneg (b-s))
    rw [← sq,sq_abs,sub_sq_comm b s] at K
    have N := data.local_mass S (P _ (narrow hs))
    rw [B,H,abs_le]
    unfold m
    constructor <;> linarith only [N,K,abs_nonneg (b-s)]
  have out := Rate.accuracy A ok C lip n
  rw [B,scaled,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10)] at out
  unfold output
  linarith only [out,show 0 < (1/2:ℝ)^n by positivity]

end Arc
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Arc.approximate
