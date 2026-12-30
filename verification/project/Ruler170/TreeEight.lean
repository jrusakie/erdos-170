module

public import Ruler170.TreeCoreRows

/-!
# Branch semantics for the eight localization rows

The last two rows compare the folded excess to the actual initial mass.
The two disjoint intervals after 0.18 are open at the left endpoint.
All eight rows are evaluated on a single pair of measures.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Localization
open Windows SparseRulers Reduction

def Reached (μ : Measure ℝ) : Prop :=
  ∃ q : Rates, q.Valid ∧ q.Eight μ (waste μ 0.16) (waste μ 0.20)

def AfterLeft : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    Branches.LeftMass μ → Reached μ

def Oriented : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    Reached μ ∨ Reached (reflect μ)

end Ruler170.Localization

namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic SparseRulers Reduction Ruler170.Localization

def strip (a b : ℝ) := window (Ioc a b) measurableSet_Ioc

def prices (q : Rates) :=
  q.rate 0.18 • strip 0.18 0.20 + q.rate 0.20 • strip 0.20 0.22

def excessRow (t c : ℝ) := Fact.row ((2*c) • initialWindow) (-closed t 1) 0

def eight (q : Rates) : Context :=
  [down initialWindow q.u,up initialWindow 0.63028717,
   up (square q.p - q.v • initialWindow) 0,
   up (closed 0.05 0.07 + (11.4*q.z/q.u) • first) (5.70*q.z*(0.06-q.z)),
   up (closed 0.05 0.18 + prices q) 0.004416,
   up (closed 0 0.18 + prices q) 0.63281246,
   excessRow 0.16 0.00059053,excessRow 0.20 0.00024125]

theorem eight_length (q : Rates) : (eight q).length = 8 := rfl

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem strip_eval (a b : ℝ) : action μ (strip a b) = μ.real (Ioc a b) := by
  change (∫ x, (strip a b).val x ∂μ) = _
  simp only [strip,window,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one]

theorem prices_eval (q : Rates) : action μ (prices q) = q.charge μ := by
  rw [prices,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,strip_eval,strip_eval]
  rfl

theorem excess_iff (t c : ℝ) :
    (excessRow t c).Holds μ ν ↔ ν.real (Icc t 1) ≤ 2*initial μ*c := by
  rw [excessRow,Fact.Holds,map_smul,map_neg,initial_eval,closed_eval,smul_eq_mul]
  constructor <;> intro k <;> linarith only [k]

theorem eight_iff (q : Rates) :
    Assumptions μ ν (eight q) ↔ q.Eight μ (ν.real (Icc 0.16 1)) (ν.real (Icc 0.20 1)) := by
  simp only [eight,cons,nil,and_true,up_iff,down_iff,excess_iff,map_sub,map_add,map_smul,
    smul_eq_mul,sub_nonpos,initial_eval,square_eval,first_eval,prices_eval,closed_eval,
    div_mul_eq_mul_div]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,by rw [← mul_div_assoc]; exact d,e,f,g,h⟩
  intro u
  exact ⟨u.low,u.high,u.sq,by rw [mul_div_assoc]; exact u.short,u.gap,u.total,u.early,u.late⟩

theorem reached_of_outcome {qs : List Rates} (ok : ∀ q ∈ qs, q.Valid)
    (hf : Feasible μ) (out : Outcome μ (fold μ) (qs.map eight)) : Reached μ := by
  obtain ⟨_,m,h⟩ := out
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp m
  have e := (eight_iff μ (fold μ) q).mp h
  rw [even hf (by norm_num : (0:ℝ) < 0.16),even hf (by norm_num : (0:ℝ) < 0.20)] at e
  exact ⟨q,ok q g,e⟩

theorem Derives.eight_after {p : Schedule} {qs : List Rates}
    (loc : Derives p [leftHalf] (qs.map eight)) (ok : ∀ q ∈ qs, q.Valid) : AfterLeft := by
  intro ρ fin hf hc left
  have a : leftHalf.Holds ρ (fold ρ) := by rw [leftHalf,down_iff,left_eval]; exact left
  exact reached_of_outcome ρ ok hf (loc.sound (frame p hf hc) (mem_ae_iff.mpr hf.1)
    (supported hf) ((cons ρ (fold ρ)).mpr ⟨a,nil ρ (fold ρ)⟩))

theorem RootArc.nine_oriented (n : RootArc.Nine) (l : AfterLeft) : Oriented := by
  intro ρ fin hf hc
  rcases positive_sector ρ RootArc.tone with s|s
  · exact Or.inl (l ρ fin hf hc (RootArc.left_of_nine n hf hc s))
  have hr := reflect_feasible hf
  have cut : ((reflect ρ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  exact Or.inr (l _ inferInstance hr cut (RootArc.left_of_nine n hr cut s))

end Ruler170.Branches.Trees

open Ruler170.Branches.Trees
#check @eight_iff
#check @Derives.eight_after
#print axioms eight_iff
#print axioms Derives.eight_after
#print axioms RootArc.nine_oriented
