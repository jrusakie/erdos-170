module

public import Ruler170.WeightMinimum

/-! A quantitative integer formula under explicit hypotheses on the minimizer.
The natural number procedure has no inputs beyond its dimension. -/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
namespace Ruler170.Weights
open Stationary

def fraction (m : ℕ) : ℚ := (minimum m : ℚ)/m^2

def simple (n : ℕ) : ℚ := fraction (2^(n+2))

def Lower (c : ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ → c ≤ μ.real (Icc 0 1)

def Reached (c : ℝ) : Prop :=
  ∃ a b h, Candidate a b h ∧ c = mass a h

variable {m : ℕ} (hm : 0 < m) {a b c : ℝ} {h : ℝ → ℝ}

include hm in
theorem Lower.bound (H : Lower c) :
    c ≤ (fraction m:ℝ) := by
  obtain ⟨u,T,E⟩ := attained m
  have B := H _ (trial hm (tail u) u.1.val).finite (T.feasible hm)
  rw [measure_mass hm] at B
  rw [fraction,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,← E]
  exact B

include hm in
theorem bounded (p : Candidate a b h) :
    (fraction m:ℝ) < mass a h + (h 1+1)/m + 1/(m:ℝ)^2 ∧
    (fraction m:ℝ) < mass a h + 4/m := by
  let A := ⌈a*m^2⌉₊
  let v (i : ℕ) := ⌈h (edge m (i+1))*m⌉₊
  have r : Rounds m A v a h := ⟨rfl,fun _ _ ↦ rfl⟩
  have L := (r.valid hm p).minimum_le
  have U : (fraction m:ℝ) ≤ (total m A v:ℝ)/m^2 := by
    rw [fraction,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast L) (sq_nonneg _)
  exact ⟨U.trans_lt (r.tight hm p),U.trans_lt (r.accurate hm p)⟩

include hm in
theorem enclosure (H : Lower c) (E : Reached c) :
    (fraction m:ℝ) - 4/m < c ∧ c ≤ (fraction m:ℝ) := by
  obtain ⟨a,b,h,p,rfl⟩ := E
  exact ⟨sub_lt_iff_lt_add.mpr (bounded hm p).2,H.bound hm⟩

theorem error (H : Lower c) (E : Reached c) (n : ℕ) :
    |(simple n:ℝ) - c| < (1/2:ℝ)^n := by
  obtain ⟨l,u⟩ := enclosure (by positivity : 0 < 2^(n+2)) H E
  rw [simple,abs_of_nonneg (sub_nonneg.mpr u)]
  have B : (4:ℝ)/((2^(n+2):ℕ):ℝ) = (1/2:ℝ)^n := by
    push_cast
    rw [pow_add,div_pow,one_pow]
    ring
  linarith only [l,B]

theorem identifies (H : Lower c) (E : Reached c) (x : ℝ) :
    x = c ↔ ∀ n : ℕ, |(simple n:ℝ) - x| < (1/2:ℝ)^n := by
  constructor
  · rintro rfl
    exact error H E
  intro T
  by_contra e
  have p := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨n,d⟩ := exists_pow_lt_of_lt_one (half_pos p) (by norm_num : (1/2:ℝ) < 1)
  have t := T n
  rw [abs_sub_comm] at t
  linarith only [d,t,error H E n,abs_sub_le x (simple n:ℝ) c]

end Ruler170.Weights
open Ruler170.Weights
#check @enclosure
#check @identifies
#print axioms simple
#print axioms enclosure
#print axioms identifies
