module

public import Ruler170.FrequencyForm

/-!
# Two endpoint bounds for the spectral estimate

The monotonicity observation is due to the global comparison report (round 1,
seat 2). We also pay for the actual charge out of the original lower margin
at the smaller endpoint, keeping the projected forms unchanged.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Reduction Windows

def LowVertices (k d t w target : ℝ) : Prop :=
  ∀ β ∈ ({-0.0048,0.0071} : Set ℝ), target ≤ expression k d t w 0.6219 β

theorem expression_mono {k d t w a a' β : ℝ} (ht : 0 ≤ t) (hw : w ≤ 0)
    (hp : 0 < a) (le : a ≤ a') :
    expression k d t w a β ≤ expression k d t w a' β := by
  have hp' := hp.trans_le le
  unfold expression
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right le ht)) ?_
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left le (by norm_num)) hw)

theorem LowVertices.vertices {k d t w target : ℝ} (p : LowVertices k d t w target)
    (ht : 0 ≤ t) (hw : w ≤ 0) : Vertices k d t w target := by
  intro a ha β hβ
  have le : 0.6219 ≤ a := by
    rcases (show a = 0.6219 ∨ a = 0.6303 from ha) with h|h
    · exact h.ge
    rw [h]
    norm_num
  exact (p β hβ).trans (expression_mono ht hw (by norm_num) le)

theorem level_nonneg (σ : Measure ℝ) : 0 ≤ level σ :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {b q k d target : ℝ}

theorem vertices_of_low (e : charge b σ ≤ radius*q)
    (p : LowVertices k d (level σ) (pair b σ-radius*q) target) :
    Vertices k d (level σ) (pair b σ-radius*q) target :=
  p.vertices (level_nonneg σ) (sub_nonpos.mpr (pair_le.trans e))

/-- Use the free scalar in density_bound only for this inequality.
The mass of the spectral measure stays q in every other estimate. -/
theorem density_charge {μ : Measure ℝ} (a : 0 < initial μ) :
    (pair b σ - charge b σ)/(2*initial μ) ≤ actual μ b σ := by
  have E : radius * (charge b σ / radius) = charge b σ :=
    mul_div_cancel₀ _ (by norm_num [radius])
  have H := density_bound a E.ge
  rwa [E] at H

/-- At the lower endpoint, 0.0073 < 2 * 0.6219 * (0.00593 - 0.00006). -/
theorem charge_vertices (n : 0 ≤ q) (e : charge b σ ≤ 0.1582*q)
    (p : LowVertices k d (level σ) (pair b σ-radius*q) (target+0.00593*q)) :
    Vertices k d (level σ) (pair b σ-charge b σ) (target+0.00006*q) := by
  refine LowVertices.vertices ?_ (level_nonneg σ) (sub_nonpos.mpr pair_le)
  intro β hβ
  have H := p β hβ
  unfold expression radius at H
  unfold expression
  rw [add_comm _ (_ / (2 * 0.6219)),← _root_.sub_le_iff_le_add,le_div_iff₀ (by norm_num)] at H ⊢
  linarith only [H,e,n]

theorem apply_low_margin {μ : Measure ℝ} [IsFiniteMeasure μ] {β price : ℝ}
    (m : σ.real univ = q) (e : charge b σ ≤ 0.1582*q)
    (v : variance μ ≤ 0.0000163)
    (l : 0.6219 ≤ initial μ) (r : initial μ ≤ 0.630288) (z : -0.0048 ≤ β) (h : β ≤ 0.0071)
    (f : initial μ * loss (variance μ) σ ≤ price)
    (p : LowVertices k d (level σ) (pair b σ-radius*q) (target+0.00593*q)) :
    target + 0.00006*q - floorLoss (variance μ)*q - price ≤
      k + β*d + initial μ*shifted μ σ + actual μ b σ := by
  have a : 0 < initial μ := lt_of_lt_of_le (by norm_num) l
  have n : 0 ≤ q := m ▸ measureReal_nonneg
  have X := interpolate (charge_vertices n e p) (sub_nonpos.mpr pair_le)
    l (r.trans (by norm_num)) z h
  unfold expression at X
  linarith only [X,f,density_charge (b := b) (σ := σ) a,floor_cost a r v m]

end Ruler170.Spectral

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Ruler170.Reduction Ruler170.Spectral

variable {s : Setting} (u : Smoothed s) {q x y : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ]

theorem frequencies_of_low (m : σ.real univ = q) (front : u.frontForm = shifted s.μ σ)
    (density : u.densityForm = actual s.μ s.b σ) (e : Spectral.charge s.b σ ≤ radius*q)
    (tail : s.A * loss s.V σ ≤ leakage s.V)
    (low : LowVertices u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*q)
      (0.041*q+x+0.25*y)) : u.Frequencies q x y σ :=
  ⟨m,front,density,e,tail,vertices_of_low e low⟩

structure LowFrequencies (q x y : ℝ) (σ : Measure ℝ) : Prop where
  mass : σ.real univ = q
  front : u.frontForm = shifted s.μ σ
  density : u.densityForm = actual s.μ s.b σ
  pair_bound : Spectral.charge s.b σ ≤ 0.1582*q
  tail : s.A * loss s.V σ ≤ leakage s.V
  low : LowVertices u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*q)
    (0.041*q+x+0.25*y+0.00593*q)

theorem quadratic_of_low (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    (H : u.LowFrequencies q x y σ) :
    0.041*q+x+0.25*y+0.00006*q - floorLoss s.V*q - leakage s.V ≤ u.quadratic := by
  have p := abs_le.mp (s.shift_cap d l)
  have E := apply_low_margin H.mass H.pair_bound (d.var_le.trans (by norm_num)) (s.lo d) d.high
    (s.low_beta d) (show s.β ≤ 0.0071 by linarith only [p.2]) H.tail H.low
  rw [u.split_form,H.front,H.density]
  exact E

theorem parts_of_low (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    (H : u.LowFrequencies q x y σ) (C : u.Direct q) : u.Parts q x y := by
  have n : 0 ≤ q := H.mass ▸ measureReal_nonneg
  have E := u.quadratic_of_low d l H
  unfold Direct at C
  unfold Parts Cluster.Inputs
  unfold leakage floorLoss at E
  by_cases e : s.V = 0
  · rw [ite_eq_left e] at C ⊢
    rw [ite_eq_left e,ite_eq_left e] at E
    exact ⟨C.1,C.2.1,C.2.2,by linarith only [E,n]⟩
  rw [ite_eq_right e] at C ⊢
  rw [ite_eq_right e,ite_eq_right e] at E
  exact ⟨C.1,C.2.1,C.2.2,by linarith only [E,n]⟩

end Ruler170.Borel.Smoothed
#check @Ruler170.Spectral.charge_vertices
#check @Ruler170.Borel.Smoothed.parts_of_low
#print axioms Ruler170.Spectral.expression_mono
#print axioms Ruler170.Spectral.vertices_of_low
#print axioms Ruler170.Spectral.density_charge
#print axioms Ruler170.Spectral.charge_vertices
#print axioms Ruler170.Spectral.apply_low_margin
#print axioms Ruler170.Borel.Smoothed.frequencies_of_low
#print axioms Ruler170.Borel.Smoothed.quadratic_of_low
#print axioms Ruler170.Borel.Smoothed.parts_of_low
