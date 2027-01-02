module

public import Ruler170.TreeFacts

/-!
# The complete list of output inequalities

The terminal alternative consists of the common tests followed by
one consistent leaf. Its three folded windows use the second input.
No mixing of estimates from different leaves is permitted.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization Ruler170.Reduction Windows

def initialWindow := left (1/20)

def tail (x v : ℝ) := up (closed x 0.16 - v • initialWindow) 0

def expr (x v : ℝ) := closed 0 x - v • closed 0 0.16

def common : Context :=
  [up initialWindow 0.63028717, up first 0.004616,
   tail 0.015 0.109788,tail 0.02 0.050249,tail 0.025 0.029782,
   tail 0.03 0.019933,tail 0.035 0.014121,tail 0.04 0.010457,
   up (closed 0.05 0.16) 0.004008,up (closed 0.05 0.18) 0.004031,
   up (closed 0.05 0.20) 0.007665,up (closed 0.06 0.16) 0.002731,
   up (closed 0.08 0.16) 0.001507,up (closed 0.10 0.16) 0.000956,
   up (closed 0.12 0.16) 0.000679,up (closed 0.14 0.16) 0.000645,
   wasteUp (closed 0.16 1) 0.000735,wasteUp (closed 0.20 1) 0.000301,
   wasteUp (closed 0.40 1) 0.000095]

def particular (L : Leaf) : Context :=
  [down initialWindow L.low,up (square L.pos) L.sq,up first L.fst,
   up (closed 0.03 0.16) L.f30,up (closed 0.05 0.16) L.g16,up (closed 0.05 0.18) L.g18,
   up (closed 0 0.16) L.top,down (expr 0.18 c₁) L.l18,down (expr 0.20 c₂) L.l20,
   up (expr 0.18 c₁) L.u18,up (expr 0.20 c₂) L.u20,up (expr 0.22 c₃) L.u22,
   wasteUp (closed 0.16 1) (2*L.low*0.00059053),
   wasteUp (closed 0.20 1) (2*L.low*0.00024125)]

def targets : Alternatives := boxes.map fun L ↦ common ++ particular L

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem initial_eval : action μ initialWindow = initial μ := left_eval μ _

theorem first_eval : action μ first = ∫ x, x ∂front μ := by
  change (∫ x, first.val x ∂μ) = _
  simp only [first,integral_indicator measurableSet_Ico,front,id]

theorem square_eval (t : ℝ) : action μ (square t) = second μ t := by
  change (∫ x, (square t).val x ∂μ) = _
  simp only [square,integral_indicator measurableSet_Ico,front,second]

theorem expr_eval (x v : ℝ) :
    action μ (expr x v) = μ.real (Icc 0 x) - v*μ.real (Icc 0 0.16) := by
  rw [expr,map_sub,map_smul,smul_eq_mul,closed_eval,closed_eval]

theorem tail_iff (x v : ℝ) : (tail x v).Holds μ ν ↔ μ.real (Icc x 0.16) ≤ initial μ*v := by
  rw [tail,up_iff,map_sub,map_smul,smul_eq_mul,closed_eval,initial_eval,sub_nonpos,mul_comm]

theorem uniform (h : Assumptions μ ν common) :
    Uniform μ (ν.real (Icc 0.16 1)) (ν.real (Icc 0.20 1)) (ν.real (Icc 0.40 1)) := by
  simp only [common,cons,nil,and_true,up_iff,tail_iff,waste_iff,initial_eval,
    first_eval,closed_eval] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,s,t⟩ := h
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,s,t⟩

theorem leaf {L : Leaf} (h : Assumptions μ ν (particular L)) :
    L.Tests μ (ν.real (Icc 0.16 1)) (ν.real (Icc 0.20 1)) := by
  simp only [particular,cons,nil,and_true,up_iff,down_iff,waste_iff,initial_eval,
    first_eval,square_eval,expr_eval,closed_eval] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩ := h
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩

theorem result (h : Outcome μ ν targets) : Coordinates μ ν := by
  obtain ⟨_,m,h⟩ := h
  obtain ⟨L,q,rfl⟩ := List.mem_map.mp m
  have E := (append μ ν).mp h
  exact ⟨uniform μ ν E.1,L,q,leaf μ ν E.2⟩

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.result
