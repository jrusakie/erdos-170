module

public import Ruler170.BinCertificate

/-!
# A language for the localization calculation

A formula is a lower bound for a linear expression, an interval for a
squared modulus, or a closed arc. Only its interpretation takes measures.
The branch with all conclusions in one list uses the same pair throughout.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

inductive Fact
  | row (f g : Test) (b : ℝ)
  | band (t l h : ℝ)
  | arc (t θ D : ℝ)

abbrev Context := List Fact
abbrev Alternatives := List Context

def massOne : Test := ⟨fun _ ↦ 1,Good.const _⟩
def wave (t : ℝ) : Test := ⟨score t,good_score t⟩
def cosTest (t : ℝ) : Test := ⟨c t,good_c t⟩
def sinTest (t : ℝ) : Test := ⟨d t,good_d t⟩
def vector (t x y : ℝ) := x • cosTest t + y • sinTest t
def along (t θ : ℝ) := vector t (cos θ) (sin θ)
def across (t θ : ℝ) := vector t (-sin θ) (cos θ)

def up (f : Test) (b : ℝ) := Fact.row (-f) 0 (-b)
def down (f : Test) (b : ℝ) := Fact.row f 0 b
def wasteUp (g : Test) (b : ℝ) := Fact.row 0 (-g) (-b)

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Fact.Holds : Fact → Prop
  | .row f g b => b ≤ action μ f + action ν g
  | .band t l h => power μ t ∈ Icc l h
  | .arc t θ D => sector μ t θ D

def Assumptions (Γ : Context) := ∀ a ∈ Γ, a.Holds μ ν

def Outcome (goals : Alternatives) := ∃ Γ ∈ goals, Assumptions μ ν Γ

theorem cons {a : Fact} {Γ : Context} :
    Assumptions μ ν (a::Γ) ↔ a.Holds μ ν ∧ Assumptions μ ν Γ := by
  simp [Assumptions]

theorem nil : Assumptions μ ν [] := by simp [Assumptions]

theorem append {Γ Δ : Context} :
    Assumptions μ ν (Γ++Δ) ↔ Assumptions μ ν Γ ∧ Assumptions μ ν Δ := by
  exact ⟨fun h ↦ ⟨fun a m ↦ h a (List.mem_append_left _ m),
    fun a m ↦ h a (List.mem_append_right _ m)⟩,
    fun h a m ↦ (List.mem_append.mp m).elim (h.1 a) (h.2 a)⟩

theorem massOne_eval : action μ massOne = μ.real Set.univ := by
  change (∫ _ : ℝ, (1:ℝ) ∂μ) = _
  rw [integral_const,smul_eq_mul,mul_one]

theorem left_eval (t : ℝ) : action μ (left t) = μ.real (Ico 0 t) := by
  change (∫ x, (left t).val x ∂μ) = _
  simp only [left,window,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one]

theorem right_eval (t : ℝ) : action μ (right t) = μ.real (Ioc (1-t) 1) := by
  change (∫ x, (right t).val x ∂μ) = _
  simp only [right,window,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one]

theorem closed_eval (u v : ℝ) : action μ (closed u v) = μ.real (Icc u v) := by
  change (∫ x, (closed u v).val x ∂μ) = _
  simp only [closed,window,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one]

theorem vector_eval (t x y : ℝ) :
    action μ (vector t x y) = x*re μ t + y*im μ t := by
  rw [vector,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem along_eval (t θ : ℝ) : action μ (along t θ) = project μ t θ := by
  rw [along,vector_eval,project,mul_comm (cos θ),mul_comm (sin θ)]

theorem across_eval (t θ : ℝ) : action μ (across t θ) = normal μ t θ := by
  rw [across,vector_eval,normal]
  ring

theorem wave_eval (t : ℝ) : action μ (wave t) = ∫ x, score t x ∂μ := rfl

theorem up_iff (f : Test) (b : ℝ) : (up f b).Holds μ ν ↔ action μ f ≤ b := by
  simp [up,Fact.Holds]

theorem down_iff (f : Test) (b : ℝ) : (down f b).Holds μ ν ↔ b ≤ action μ f := by
  simp [down,Fact.Holds]

theorem waste_iff (g : Test) (b : ℝ) : (wasteUp g b).Holds μ ν ↔ action ν g ≤ b := by
  simp [wasteUp,Fact.Holds]

end Ruler170.Branches.Trees
