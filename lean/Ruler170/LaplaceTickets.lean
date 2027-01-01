module

public import Ruler170.LaplaceTariff

/-! Suma de modos con bandas propias en una misma medida orientada. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

abbrev Cargo := List (Gauge × Mode)

def sideA : Cargo → Panel
  | [] => flatPanel (.const 0)
  | (_,m)::ms => plus (leftColumn library.read m) (sideA ms)

def sideB : Cargo → Panel
  | [] => flatPanel (.const 0)
  | (_,m)::ms => plus (rightColumn library.read m) (sideB ms)

def rebate : Cargo → ℤ
  | [] => 0
  | (_,m)::ms => m.bid + rebate ms

def valid : Cargo → Bool
  | [] => true
  | (g,m)::ms => Extra.check g m && valid ms

structure Ticket where
  core : Leaf
  tax : Tariff
  more : Cargo
  gross : ℤ

def Ticket.accept (P : List Slice) (r v : ℤ) (w : Ticket) : Bool :=
  w.tax.pays w.gross r v (rebate w.more) && valid w.more &&
    w.core.issue library.read P w.gross (plus w.tax.panel (sideA w.more))
      (plus (flatPanel (.const 0)) (sideB w.more))

noncomputable section

def Present (μ : Measure ℝ) [IsFiniteMeasure μ] : Cargo → Prop
  | [] => True
  | (g,m)::ms => InArc μ m.s ∧ (g.belt m.s.k).Holds μ (fold μ) ∧ Present μ ms

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf hc

theorem joint_more {M : Cargo} (h : Present μ M) (d : valid M = true) :
    Joint μ (sideA M) (sideB M) (-(rebate M:ℝ)) := by
  induction M with
  | nil =>
    exact ⟨0,0,Quote.zero,Quote.zero,by simp [rebate]⟩
  | cons gm ms ih =>
    obtain ⟨g,m⟩ := gm
    rw [Present] at h
    rw [valid,Bool.and_eq_true] at d
    rw [sideA,sideB,rebate,Int.cast_add,neg_add]
    exact (issued hf hc h.1 h.2.1 d.1).add (ih h.2.2 d.2)

theorem Ticket.above (hL : LeftMass μ) {r v : ℤ} {P : List Slice} {w : Ticket}
    (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000)
    (l : Known μ P) (c : Present μ w.more) (e : w.accept P r v = true) : Above μ v := by
  rw [accept,Bool.and_eq_true,Bool.and_eq_true] at e
  have j := (Tariff.quoted hf hc hL w.tax h).add (joint_more hf hc c e.1.2)
  exact Tariff.above hL e.1.1 (Joint.quote hf hc l e.2 j)

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @Ticket.above
#print axioms joint_more
#print axioms Ticket.above
