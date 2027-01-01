module

public import Ruler170.PairLoss

/-! # Reduction of the form to the four fixed parameter pairs -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral

def expression (k d t w a β : ℝ) := k + β*d + a*t + w/(2*a)

def Vertices (k d t w target : ℝ) : Prop :=
  ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ β ∈ ({-0.0048,0.0071} : Set ℝ),
    target ≤ expression k d t w a β

theorem interpolate {k d t w target a β : ℝ} (p : Vertices k d t w target) (s : w ≤ 0)
    (l : 0.6219 ≤ a) (r : a ≤ 0.6303) (z : -0.0048 ≤ β) (h : β ≤ 0.0071) :
    target ≤ expression k d t w a β := by
  have E (u : ℝ) (hu : u ∈ ({0.6219,0.6303} : Set ℝ)) :
      target ≤ expression k d t w u β := by
    obtain ⟨L,R⟩ : target ≤ expression k d t w u (-0.0048) ∧
        target ≤ expression k d t w u 0.0071 := ⟨p u hu _ (by simp),p u hu _ (by simp)⟩
    unfold expression at L R ⊢
    rcases le_total 0 d with a|b
    · linarith only [L,mul_le_mul_of_nonneg_right z a]
    linarith only [R,mul_le_mul_of_nonpos_right h b]
  have L := E 0.6219 (by simp)
  have R := E 0.6303 (by simp)
  unfold expression at L R ⊢
  field_simp at L R
  have hp : 0 < a := by linarith only [l]
  have X := mul_le_mul_of_nonneg_left L (mul_nonneg hp.le (sub_nonneg.mpr r))
  have Y := mul_le_mul_of_nonneg_left R (mul_nonneg hp.le (sub_nonneg.mpr l))
  have Z := mul_nonpos_of_nonpos_of_nonneg s (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r))
  rw [add_comm _ (w/(2*a)),← _root_.sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [X,Y,Z]

open Reduction Windows

theorem apply_vertices {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {b q β k d price target : ℝ} (m : σ.real univ = q) (e : charge b σ ≤ radius*q)
    (v : variance μ ≤ 0.0000163)
    (l : 0.6219 ≤ initial μ) (r : initial μ ≤ 0.630288) (z : -0.0048 ≤ β) (h : β ≤ 0.0071)
    (f : initial μ * loss (variance μ) σ ≤ price)
    (p : Vertices k d (level σ) (pair b σ-radius*q) target) :
    target - floorLoss (variance μ)*q - price ≤
      k + β*d + initial μ*shifted μ σ + actual μ b σ := by
  have a : 0 < initial μ := lt_of_lt_of_le (by norm_num) l
  have X := interpolate p (sub_nonpos.mpr (pair_le.trans e)) l (r.trans (by norm_num)) z h
  unfold expression at X
  linarith only [X,f,density_bound a e,floor_cost a r v m]

end Ruler170.Spectral
#print axioms Ruler170.Spectral.apply_vertices
