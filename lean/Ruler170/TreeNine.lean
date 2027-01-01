module

public import Ruler170.TreeFirstChild

/-!
# The nine remaining sectors

Each branch can be proved on its own schedule, or directly for the
measure. The competitor and its folded excess stay fixed throughout.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Borel Harmonic SparseRulers Reduction Ruler170.Localization

def firstSchedule : Schedule := ⟨{tone,11,17,4.3},∅,∅,∅⟩

theorem firstDone : Derives firstSchedule [(cuts 0).atom tone] [[leftHalf]] := by
  apply First.child
  simp [First.Tones,firstSchedule,Schedule.freqs]

def Solved (i : Fin 10) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    sector μ tone (cuts i).center (cuts i).radius → LeftMass μ

def Nine : Prop := ∀ i : Fin 9, Solved i.succ

def LocalAfterLeft : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    LeftMass μ → Located μ

theorem solved_of_derives {i : Fin 10} {p : Schedule}
    (h : Derives p [(cuts i).atom tone] [[leftHalf]]) : Solved i := by
  intro μ fin hf hc sec
  have H : ((cuts i).atom tone).Holds μ (fold μ) := sec
  obtain ⟨Γ,hΓ,e⟩ := h.sound (frame p hf hc) (mem_ae_iff.mpr hf.1) (supported hf)
    ((cons μ (fold μ)).mpr ⟨H,nil μ (fold μ)⟩)
  rw [List.mem_singleton.mp hΓ] at e
  have v := e leftHalf List.mem_cons_self
  rw [leftHalf,down_iff,left_eval] at v
  exact v

theorem zero_solved : Solved 0 := solved_of_derives firstDone

theorem local_of_derives {q : Schedule} (h : Derives q [leftHalf] requested) :
    LocalAfterLeft := by
  intro μ fin hf hc left
  apply h.located_of_left hf hc
  rw [leftHalf,down_iff,left_eval]
  exact left

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem angle_of_phase (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {x : ℝ} (hx : phase μ tone x) (h : top.Contains x) : 1.241 ≤ x ∧ x ≤ 2.82 := by
  obtain ⟨Γ,e,H⟩ := Even.root_rows.sound (frame Even.chart hf hc)
    (mem_ae_iff.mpr hf.1) (supported hf) (nil μ (fold μ))
  rw [List.mem_singleton.mp e] at H
  have b : bandRow.Holds μ (fold μ) := by
    obtain ⟨u,v⟩ := roots hf hc tone_pos
    exact ⟨tone_base.trans u,v⟩
  have E := (cons μ (fold μ)).mpr (And.intro b H)
  have f := (first (Γ := bandRow::rows) (by simp [rows]) List.mem_cons_self).allowed E hx
  have g := (second (Γ := bandRow::rows) (by simp [rows]) List.mem_cons_self).allowed E hx
  have a := first_cut h f
  exact ⟨(inside.mp a).1,second_cut a g⟩

theorem left_of_nine (n : Nine) (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (s : sector μ tone (π/2) (π/2)) :
    LeftMass μ := by
  obtain ⟨x,hx,a⟩ := s
  obtain ⟨l,u⟩ := angle_of_phase hf hc hx a
  obtain ⟨i,m⟩ := cover l u
  have e : Solved i := by
    cases i using Fin.cases with
    | zero => exact zero_solved
    | succ j => exact n j
  exact e μ inferInstance hf hc (Arc.move hx m)

theorem locate (n : Nine) (l : LocalAfterLeft) : LocalizationTest := by
  intro μ fin hf hc
  rcases positive_sector μ tone with s|s
  · exact Or.inl (l μ fin hf hc (left_of_nine n hf hc s))
  have hr := reflect_feasible hf
  have cut : ((reflect μ).real (Icc 0 1))^2 ≤ 2.43677664 := by
    rw [mass_reflect]
    exact hc
  exact Or.inr (l _ inferInstance hr cut (left_of_nine n hr cut s))

end Ruler170.Branches.Trees.RootArc

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Branches.Trees.RootArc
open scoped Topology

theorem erdos170.nine_lower (n : Nine) (l : LocalAfterLeft)
    {B : Source} (g : Affine.PositiveProgram B) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.positive_lower (locate n l) g

theorem erdos170.nine_value (n : Nine) (l : LocalAfterLeft)
    {B : Source} (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.nine_lower n l g)

end Erdos170

open Ruler170.Branches.Trees.RootArc
#check @zero_solved
#check @angle_of_phase
#check @Erdos170.erdos170.nine_lower
#check @Erdos170.erdos170.nine_value
#print axioms zero_solved
#print axioms angle_of_phase
#print axioms locate
#print axioms Erdos170.erdos170.nine_lower
#print axioms Erdos170.erdos170.nine_value
