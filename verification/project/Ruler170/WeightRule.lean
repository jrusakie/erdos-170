module

public import Ruler170.WeightMass

/-!
A formula for any sequence with a certified variational limit.
The last application to the ruler sequence needs only four facts.
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Ruler170.Weights
open Stationary

def Converges (F : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n => (F n:ℝ) / √n) atTop (𝓝 x)

structure Evaluation (F : ℕ → ℕ) (c : ℝ) : Prop where
  value : answer = c
  limit : Converges F answer
  interval : ∀ {m : ℕ}, 0 < m →
    (fraction m:ℝ) - (13/5)/m < c ∧ c ≤ (fraction m:ℝ)
  every : ∀ n : ℕ, |(simple n:ℝ) - c| < (1/2:ℝ)^n
  expansion : HasSum (fun n ↦ (term n:ℝ)) (2-c) ∧
    Summable (fun n ↦ |(term n:ℝ)|) ∧
    ∀ n : ℕ, 0 ≤ (2 - ∑ i ∈ Finset.range n, (term i:ℝ)) - c ∧
      (2 - ∑ i ∈ Finset.range n, (term i:ℝ)) - c < (13/5)/2^n
  elementary : ∀ x : ℝ, Converges F x ↔
      ∀ n : ℕ, |(simple n:ℝ) - x| < (1/2:ℝ)^n
  criterion : ∀ x : ℝ, Converges F x ↔
      ∀ m : ℕ, 0 < m → 5*(minimum m:ℝ) - 13*m < 5*x*m^2 ∧ x*m^2 ≤ minimum m

theorem rule (F : ℕ → ℕ) (c : ℝ) (comparison : Lower c) (solution : Value c)
    (peak : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w → ∀ t, h t ≤ 1.6)
    (L : Converges F c) : Evaluation F c := by
  obtain ⟨a,b,h,w,S,e⟩ := solution
  have witness : Reached c := ⟨a,b,h,S.1,e⟩
  have interval {m : ℕ} (hm : 0 < m) :
      (fraction m:ℝ) - (13/5)/m < c ∧ c ≤ (fraction m:ℝ) := by
    refine ⟨sub_lt_iff_lt_add.mpr ?_,comparison.bound hm⟩
    rw [e]
    exact improved S.1 (peak S 1) (coarse S.1) hm
  have elementary (x : ℝ) : Converges F x ↔
      ∀ n : ℕ, |(simple n:ℝ) - x| < (1/2:ℝ)^n := by
    rw [← identifies comparison witness]
    exact ⟨fun l ↦ tendsto_nhds_unique l L,fun h ↦ h.symm ▸ L⟩
  have ac := answer_eq comparison witness
  refine ⟨ac,ac.symm ▸ L,interval,error comparison witness,?_,elementary,?_⟩
  · refine ⟨series comparison witness,(series comparison witness).summable.abs,?_⟩
    intro n
    rw [cancel]
    obtain ⟨l,u⟩ := interval (by positivity : 0 < 2^n)
    push_cast at l
    exact ⟨sub_nonneg.mpr u,by linarith only [l]⟩
  intro x
  have B (m : ℕ) (hm : 0 < m) :
      ((fraction m:ℝ) - (13/5)/m < x ∧ x ≤ (fraction m:ℝ)) ↔
      (5*(minimum m:ℝ) - 13*m < 5*x*m^2 ∧ x*m^2 ≤ minimum m) := by
    have d : 0 < (m:ℝ)^2 := by positivity
    rw [fraction,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,
      sub_lt_iff_lt_add,div_lt_iff₀ d,le_div_iff₀ d]
    rw [show (x+(13/5)/m)*m^2=x*m^2+(13/5)*m by field_simp]
    refine and_congr_left (fun _ ↦ ?_)
    constructor <;> intro t <;> linarith only [t]
  constructor
  · intro l m hm
    apply (B m hm).mp
    rw [tendsto_nhds_unique l L]
    exact interval hm
  intro h
  apply (elementary x).mpr
  intro n
  have p : 0 < 2^(n+2) := by positivity
  obtain ⟨l,u⟩ := (B _ p).mpr (h _ p)
  rw [simple,abs_of_nonneg (sub_nonneg.mpr u)]
  have C : (4:ℝ)/((2^(n+2):ℕ):ℝ) = (1/2:ℝ)^n := by
    push_cast
    rw [pow_add,div_pow,one_pow]
    ring
  have T : (13/5:ℝ)/((2^(n+2):ℕ):ℝ) ≤ 4/((2^(n+2):ℕ):ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [l,C,T]

end Ruler170.Weights
#check @Ruler170.Weights.rule
#print axioms Ruler170.Weights.Evaluation
#print axioms Ruler170.Weights.rule
