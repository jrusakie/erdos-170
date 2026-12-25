module

public import Ruler170.RateSteps
import all AllSpans

/-!
# A computable modulus for the original sequence

The answer does not use either search below. Here it is used to
certify termination of two integer searches, to give a threshold for
all spans at each precision. Do not attempt to evaluate that threshold.
-/
@[expose] public section

namespace Ruler170.Rate
open SparseRulers
open Erdos170

/-- A rational upper estimate, safely displaced from the desired value. -/
noncomputable def target (n : ℕ) : ℝ :=
  ((numerator (n+2):ℝ)+1)/2^(n+2)

theorem sandwich (n : ℕ) :
    erdos170.answer < target n ∧ target n < erdos170.answer + 1/2^n := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (erdos170.effective (n+2))
  have h : (2:ℝ) / 2^(n+2) < 1 / 2^n := by
    rw [pow_add]
    field_simp
    norm_num
  rw [target,add_div]
  rw [show (2:ℝ) = 1+1 by norm_num, add_div] at h
  constructor <;> linarith

def Seed (n s : ℕ) : Prop :=
  0 < s ∧ ((F s + 7) * 2^(n+2))^2 < (numerator (n+2)+1)^2 * s

instance (n s : ℕ) : Decidable (Seed n s) := by
  unfold Seed
  infer_instance

theorem seed_iff {n s : ℕ} (hs : 0 < s) :
    Seed n s ↔ ((F s:ℝ)+7) / Real.sqrt s < target n := by
  rw [Seed,and_iff_right hs,target,div_lt_div_iff₀ (by positivity) (by positivity)]
  conv_rhs =>
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow ((numerator (n+2):ℝ)+1),
      Real.sq_sqrt (by positivity)]
  norm_cast

theorem seed_exists (n : ℕ) : ∃ s, Seed n s := by
  have h : sInf Reference.seedCosts < target n := by
    have hh := (sandwich n).1
    rw [erdos170.answer, value_eq] at hh
    exact hh
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
  refine ⟨s+1,(seed_iff (Nat.succ_pos s)).mpr ?_⟩
  rw [minimum_eq]
  exact hs

def seed (n : ℕ) := Nat.find (seed_exists n)
def denom (s : ℕ) := F s+s+1
def index (s : ℕ) := Nat.find (CyclicBasis.good_block (denom s) (Nat.succ_pos _))

/-- This search is only for a modulus of convergence of the sequence F(N)/√N. -/
def modulus (n : ℕ) : ℕ :=
  let s := seed n
  max (max ((s+1)*bound (index s)) ((s+1)^2)) ((8*2^n)^2)

theorem upper {n N : ℕ} (hN : modulus n ≤ N) :
    (F N:ℝ)/Real.sqrt N < erdos170.answer + 1/2^n := by
  let s := seed n
  have hseed : Seed n s := Nat.find_spec (seed_exists n)
  have hs := hseed.1
  obtain ⟨A,hA,hcard⟩ := Reference.minimizer s
  have hAs : A.card = F s := hcard.trans (minimum_eq s).symm
  have hblock : Block (A.card+s+1) (index s) := by
    rw [hAs]
    exact Nat.find_spec (CyclicBasis.good_block (denom s) (Nat.succ_pos _))
  have hmax : max ((s+1)*bound (index s)) ((s+1)^2) ≤ N := (le_max_left ..).trans hN
  have hu := Reference.product_from_block hs A hA hblock N hmax
  rw [hAs, ← minimum_eq] at hu
  exact (hu.trans_lt ((seed_iff hs).mp hseed)).trans (sandwich n).2

theorem lower {n N : ℕ} (hN : modulus n ≤ N) :
    erdos170.answer - 1/2^n < (F N:ℝ)/Real.sqrt N := by
  have hlarge : (8*2^n)^2 ≤ N := (le_max_right ..).trans hN
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hlarge
  have h : Reference.rulerConstant ≤ ((Reference.F N:ℝ)+7) / Real.sqrt N :=
    csInf_le ⟨1,Reference.seed_lower⟩ (Reference.seed_mem hn)
  have hs : (8:ℝ)*2^n ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlarge)
  have hdist : (7:ℝ) / Real.sqrt N < 1/2^n := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [show (0:ℝ)<2^n by positivity]
  rw [add_div] at h
  rw [erdos170.answer, value_eq, minimum_eq]
  linarith only [h,hdist]

end Ruler170.Rate

namespace Erdos170

/-- The witness depends only on n. Every N at or above it is covered. -/
theorem erdos170.modulus (n N : ℕ) (hN : Ruler170.Rate.modulus n ≤ N) :
    |(F N:ℝ)/Real.sqrt N - erdos170.answer| < 1/2^n := by
  rw [abs_lt]
  constructor <;> linarith only [Ruler170.Rate.lower hN,Ruler170.Rate.upper hN]

end Erdos170
#print axioms Erdos170.erdos170.modulus

namespace Ruler170.Boundary
open Finset

/-- The gap between (2) and the display after (5) in Erdős–Gál (1948).
Here s=1, p=3, m=13, N=27 and M=1. The conclusion that the displayed
union covers all distances is false, even allowing cross-differences. -/
def D : Finset ℕ := {0,1,3,9}
def marks : Finset ℕ :=
  (({0,1} : Finset ℕ) ×ˢ D).image (fun z => z.1*13+z.2) ∪
    (range 2 ∪ (range 3).image (fun i => 27-i))

theorem uncovered :
    Erdos170.F 1 = 2 ∧
    ({0,1} : Finset ℕ) ∈ Erdos170.PerfectRulersLengthN 1 ∧
    Nat.Prime 3 ∧ 3^2+3+1 = (13:ℕ) ∧ 27 - (1+1)*13 = (1:ℕ) ∧
    D.card = 4 ∧
    (∀ r ∈ range 13, ∃ a ∈ D, ∃ b ∈ D, (a+13-b)%13 = r) ∧
    (∀ x ∈ marks, x ≤ 27) ∧
    (∀ x ∈ marks, ∀ y ∈ marks, y-x ≠ 20) := by
  decide +kernel

end Ruler170.Boundary
#print axioms Ruler170.Boundary.uncovered
