module

public import Ruler170.Clipping
public import Ruler170.Condensation
public import Ruler170.Variation

/-!
# Canonical deviation and its total mass
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Split
open Windows SparseRulers Reduction Ruler170.Dual Stationary

def shift (μ : Measure ℝ) (a b : ℝ) := initial μ + gap μ b - a
def model (μ : Measure ℝ) (a b : ℝ) (h p : ℝ → ℝ) := h + shift μ a b • p
def residual (μ : Measure ℝ) (a b : ℝ) (h p : ℝ → ℝ) :=
  density μ b - model μ a b h p

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {h p w : ℝ → ℝ}

theorem partition (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : 0 < b) (hu : b ≤ 1) :
    (cross μ).restrict (Ioo 0 b) + (clipped μ b + overflow μ b) = cross μ := by
  have dj : Disjoint (Ioo 0 b) (Icc b 1) := disjoint_left.mpr fun _ l r ↦ l.2.not_ge r.1
  rw [(clipping μ b).1,← restrict_union dj measurableSet_Icc,Ioo_union_Icc_eq_Ioc hb hu]
  exact restrict_eq_self_of_ae_mem (support_cross μ)

theorem tail_split (ha : 0 < initial μ) (hb : 0 < b) (hu : b ≤ 1) :
    gap μ b + ((∫ t, density μ b t) + excessMass μ b) = (back μ).real univ := by
  have e := congrArg (fun m : Measure ℝ ↦ m.real univ) (partition μ hb hu)
  rw [measureReal_add_apply,measureReal_add_apply,measureReal_restrict_apply_univ,mass_cross] at e
  rw [gap_eq,whole,excessMass,← add_div,← add_div,e,mul_div_cancel_left₀ _ ha.ne']

omit [IsFiniteMeasure μ] in
theorem piece (ha : 0 < initial μ) (hf : Piece b h) (hp : Piece b p) :
    Piece b (residual μ a b h p) :=
  (bounded ha b).sub (hf.add (hp.smul _))

omit [IsFiniteMeasure μ] in
theorem sandwich (ha : 0 < initial μ) (a b : ℝ) (h p : ℝ → ℝ) (t : ℝ) :
    -model μ a b h p t ≤ residual μ a b h p t ∧
    residual μ a b h p t ≤ 1/initial μ - model μ a b h p t := by
  rw [residual,Pi.sub_apply]
  exact ⟨by linarith only [(limits ha b t).1],sub_le_sub_right (limits ha b t).2 _⟩

theorem discrepancy_mass (hf : μ (Icc (0:ℝ) 1)ᶜ = 0) (ha : 0 < initial μ)
    (S : Solution a b h w) (V : Variation a b h p) :
    μ.real (Icc 0 1) - Stationary.mass a h =
      (∫ t, residual μ a b h p t) + excessMass μ b := by
  have hm := V.total S
  have hM : Integrable (model μ a b h p) :=
    (S.1.piece.add (V.piece.smul (shift μ a b))).integrable
  have ht := tail_split ha S.1.profile.start (axis_one S.1.start)
  simp only [residual,Pi.sub_apply,integral_sub (bounded ha b).integrable hM]
  simp only [model,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add S.1.integrable (V.piece.integrable.const_mul _),integral_const_mul,
    hm,shift,Stationary.mass,← total hf]
  linarith only [ht]

theorem reconstruction (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) (h p : ℝ → ℝ)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (clipped μ b).real S / initial μ =
      ∫ t in S, h t + (initial μ + gap μ b - a)*p t + residual μ a b h p t := by
  rw [← read μ b hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  simp only [residual,Pi.sub_apply,model,Pi.add_apply,Pi.smul_apply,smul_eq_mul,shift]
  ring

end Ruler170.Split
#print axioms Ruler170.Split.discrepancy_mass
