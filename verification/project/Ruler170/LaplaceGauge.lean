module

public import Ruler170.LaplaceAuxMode

/-! Bandas de módulo reutilizables con cualquier intervalo de fases. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

structure Gauge where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def g24 : Gauge := ⟨6522,7132⟩

noncomputable section

def Gauge.l (g : Gauge) : ℝ := g.lo/10000
def Gauge.h (g : Gauge) : ℝ := g.hi/10000

theorem Gauge.nn (g : Gauge) : 0 ≤ g.l := by unfold l; positivity
theorem Gauge.pos {g : Gauge} (h : 0 < g.hi) : 0 < g.h := by unfold Gauge.h; positivity

def Gauge.Band (g : Gauge) (k : ℕ) :=
  2 ≤ k ∧ k ≤ 40 ∧ g.l^2 ≤ Harmonic.base (angle k) ∧ Harmonic.cap (angle k) ≤ g.h^2

theorem gauge_check (g : Gauge) (k : ℕ) (u v : ℤ) (a : 4 < k) (b : k ≤ 40)
    (l : boxCheck k (-10^8) (-u) = true) (h : boxCheck k (10^8) v = true)
    (f : g.l ^ 2 ≤ (u:ℝ)/10^8 + 2.434467256422 - 2 -
      (((k:ℝ)/4)^2-1)*(2.43677664-2.434467256422))
    (up : (v:ℝ)/10^8 + 0.43677664 ≤ g.h ^ 2) : g.Band k := by
  have a' : 2 ≤ k := by omega
  have x := box_upper a' b (C := -10^8) (U := -u) (of_decide_eq_true l)
  have y := box_upper a' b (C := 10^8) (U := v) (of_decide_eq_true h)
  push_cast at x y
  have e : (4:ℝ) < k := by exact_mod_cast a
  have p := freq_pos
  have r : ratio (angle k) = ((k:ℝ)/4)^2 := by
    rw [ratio,ite_eq_right (show ¬angle k ≤ freq by
      unfold angle; linarith only [mul_lt_mul_of_pos_right e p])]
    unfold angle
    field_simp
  have z : 0 ≤ ((k:ℝ)/4)^2 - 1 := by nlinarith only [e]
  refine ⟨a',b,?_,?_⟩
  · apply le_max_of_le_right
    rw [r,max_eq_left z]
    linarith only [x,f,Harmonic.bounds.1,mul_le_mul_of_nonneg_left Harmonic.bounds.1.le z]
  unfold Harmonic.cap
  linarith only [y,up]

theorem band24 : g24.Band 24 := by
  apply gauge_check g24 24 7174783 7174788 <;>
    first | decide +kernel | norm_num [Gauge.l,Gauge.h,g24]

def Gauge.belt (g : Gauge) (k : ℕ) :=
  Fact.band (angle k) (g.l^2) (g.h^2)

def InArc (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Slice) : Prop :=
  s.atom.Holds μ (fold μ)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : Gauge} {s : Slice}

theorem Gauge.Band.holds {k : ℕ} (e : g.Band k) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) :
    (g.belt k).Holds μ (fold μ) := by
  have t : Step chart [] (g.belt k) :=
    .initial (supplied.1 k e.1 e.2.1) (angle_pos e.1) e.2.2.1 e.2.2.2
  exact t.sound (frame _ hf hc) (nil _ _) (mem_ae_iff.mpr hf.1) (supported hf)

theorem circle (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    InArc μ ⟨k,0,6284⟩ := by
  obtain ⟨x,r,p⟩ := polar (re μ (angle k)) (im μ (angle k))
  have a : ∃ z : ℤ, 0 ≤ x-z*(2*π) ∧ x-z*(2*π) ≤ 6284/1000 := by
    rcases le_or_gt 0 x with e|e
    · refine ⟨0,by simpa using e,?_⟩
      norm_num
      linarith only [pi_lt_d6,r.2]
    refine ⟨-1,?_,?_⟩ <;> norm_num <;> linarith only [e,pi_lt_d6,pi_pos,r.1]
  obtain ⟨z,l,h⟩ := a
  exact Arc.move (t := angle k) p (A := (⟨k,0,6284⟩:Slice).arc)
    ⟨z,(Slice.contains (s := ⟨k,0,6284⟩) (by change 0 ≤ (6284:ℕ); decide)).mpr (by simpa using And.intro l h)⟩

theorem InArc.split {k a b t : ℕ} (h : InArc μ ⟨k,a,b⟩) (l : a ≤ t) (u : t ≤ b) :
    InArc μ ⟨k,a,t⟩ ∨ InArc μ ⟨k,t,b⟩ := by
  obtain ⟨x,p,r⟩ := h
  obtain ⟨v,w⟩ := (Slice.contains (s := ⟨k,a,b⟩) (l.trans u)).mp r
  rcases le_total x ((t:ℝ)/1000) with z|z
  · exact Or.inl ⟨x,p,(Slice.contains (s := ⟨k,a,t⟩) l).mpr ⟨v,z⟩⟩
  exact Or.inr ⟨x,p,(Slice.contains (s := ⟨k,t,b⟩) u).mpr ⟨z,w⟩⟩

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @Gauge.Band.holds
#print axioms band24
#print axioms circle
#print axioms InArc.split
