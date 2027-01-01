module

public import Ruler170.SplineMass

/-! Ventanas de malla con masa posible en cada nudo, incluidos 0 y 1. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

def stepCode (k : ℕ) (w : ℤ) : Panel :=
  fun p ↦ Word.scale ((S:ℤ)*w) (.below (k+p))

def shutCode (k : ℕ) (w : ℤ) : Panel :=
  flatPanel (Word.scale ((S:ℤ)*w) (.below (k+1)))

def partCode (k l : ℕ) (w : ℤ) :=
  plus (shutCode l w) (stepCode k (-w))

noncomputable section

variable {x : ℝ} {j k l : ℕ} {w : ℤ}

theorem cell_open (h : CellAt x j) (b : k < 200) : x ∈ Ico 0 (tick k) ↔ j < k := by
  have t : (j:ℝ)/200 ≤ x := h.range.1
  have p : 0 ≤ x := le_trans (by positivity) t
  refine ⟨fun g ↦ ?_,fun g ↦ ⟨p,?_⟩⟩
  · have u := t.trans_lt g.2
    unfold tick at u
    exact_mod_cast (show (j:ℝ) < k by linarith only [u])
  have u : tick (j+1) ≤ tick k := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show j+1 ≤ k from g)
  rcases h.seam with z|z
  · have v : (k:ℝ) < 200 := by exact_mod_cast b
    have d := h.range.2.trans u
    unfold tick at d
    linarith only [v,d,z]
  exact z.trans_le u

theorem step_minor (b : k < 200) (w : ℤ) :
    Minor (stepCode k w) (fun x ↦ (w:ℝ)*(left (tick k)).val x) := by
  apply Minor.of_steps (l := fun p j ↦ if j < k+p then (S:ℤ)*w else 0)
    (fun p ↦ Word.rep_initial _ _)
  intro x j h p
  simp only [add_lt_add_iff_right,left,window,Set.indicator,cell_open h b]
  split <;> simp

/-- Al comenzar la celda k se conserva el valor negativo completo.
    En su interior la rampa sigue siendo una minorante de cero. -/
theorem shut_minor (k : ℕ) (a : w ≤ 0) :
    Minor (shutCode k w) (fun x ↦ (w:ℝ)*(closed 0 (tick k)).val x) := by
  refine ⟨fun _ j ↦ if j < k+1 then (S:ℤ)*w else 0,
    fun _ ↦ Word.rep_initial _ _,?_⟩
  intro x j h u v hu hv one mix
  by_cases e : x ∈ Icc 0 (tick k)
  · simp only [closed,window,Set.indicator_of_mem e,mul_one]
    have t := h.range.1.trans e.2
    have jk : j ≤ k := by
      unfold tick at t
      exact_mod_cast (show (j:ℝ) ≤ k by linarith only [t])
    rw [ite_eq_left (show j < k+1 by omega)]
    rcases jk.eq_or_lt with rfl|z
    · have eq := le_antisymm e.2 h.range.1
      rw [← eq, show tick (j+1) = tick j + 1/200 by linarith only [tick_step j],← eq] at mix
      have vv : v = 0 := by linarith only [mix,congrArg (fun r : ℝ ↦ r*x) one]
      simp [vv,show u = 1 by linarith only [vv,one]]
    rw [ite_eq_left (show j+1 < k+1 by omega),← add_mul,one,one_mul]
    simp
  simp only [closed,window,Set.indicator_of_notMem e,mul_zero]
  have neg : (S:ℤ)*w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) a
  apply add_nonpos
  · apply mul_nonpos_of_nonneg_of_nonpos hu
    exact_mod_cast (show (if j < k+1 then (S:ℤ)*w else 0) ≤ 0 by split <;> simp [neg])
  apply mul_nonpos_of_nonneg_of_nonpos hv
  exact_mod_cast (show (if j+1 < k+1 then (S:ℤ)*w else 0) ≤ 0 by split <;> simp [neg])

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem prefix_charge (b : k < 200) (w : ℤ) :
    Twin μ (.line (stepCode k w)) nilTrack ((w:ℝ)*μ.real (Ico 0 (tick k))) := by
  apply Twin.on_left (f := (w:ℝ) • left (tick k)) (Track.linear (step_minor b w))
  rw [map_smul,smul_eq_mul,left_eval]

theorem total_charge (k : ℕ) (a : w ≤ 0) :
    Twin μ (.line (shutCode k w)) nilTrack ((w:ℝ)*μ.real (Icc 0 (tick k))) := by
  apply Twin.on_left (f := (w:ℝ) • closed 0 (tick k)) (Track.linear (shut_minor k a))
  rw [map_smul,smul_eq_mul,closed_eval]

theorem part_charge (b : k < 200) (c : k ≤ l) (a : w ≤ 0) :
    Twin μ (.line (partCode k l w)) nilTrack ((w:ℝ)*μ.real (Icc (tick k) (tick l))) := by
  have p : 0 ≤ tick k := by unfold tick; positivity
  have q : tick k ≤ tick l := div_le_div_of_nonneg_right (by exact_mod_cast c) (by norm_num)
  have dj : Disjoint (Ico 0 (tick k)) (Icc (tick k) (tick l)) :=
    disjoint_left.mpr fun _ x y ↦ x.2.not_ge y.1
  have e := measureReal_union (μ := μ) dj measurableSet_Icc
  rw [Ico_union_Icc_eq_Icc p q] at e
  apply Twin.on_left (f := (w:ℝ) • closed 0 (tick l) + ((-w:ℤ):ℝ) • left (tick k))
    (Track.linear ((shut_minor l a).add (step_minor b (-w))))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,closed_eval,left_eval,Int.cast_neg,e]
  linarith only

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @prefix_charge
#check @part_charge
#print axioms cell_open
#print axioms shut_minor
#print axioms prefix_charge
#print axioms part_charge
