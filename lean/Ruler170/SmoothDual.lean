module

public import Ruler170.SmoothScreen

/-! Lectura de la segunda diferencia frente a las dos partes de un factor par. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem zig_ok (r : X) (f : Test) :
    Integrable (fun z ↦ read (zig f z) r) μ := by
  simp only [zig,read_sub,read_add,read_smul]
  exact ((((Borel.good (Borel.slice r f)).comp measurable_neg).integrable μ).add
    ((Borel.good (Borel.slice r f)).integrable μ)).sub (integrable_const _)

theorem zig_int (e : μ.map Neg.neg = μ) (r : X) (f : Test) :
    (∫ z, read (zig f z) r ∂μ) =
      2 * (read (mean μ f) r - μ.real univ * read f r) := by
  have h := Borel.good (Borel.slice r f)
  have E := integral_map (μ := μ) measurable_neg.aemeasurable h.meas.aestronglyMeasurable
  rw [e] at E
  simp only [zig,read_sub,read_add,read_smul]
  change (∫ z, (Borel.slice r f).val (-z) + (Borel.slice r f).val z - 2*read f r ∂μ) = _
  have L : Integrable (fun z ↦ (Borel.slice r f).val (-z)) μ :=
    (h.comp measurable_neg).integrable μ
  have P : Integrable (fun z ↦ (Borel.slice r f).val (-z) + (Borel.slice r f).val z) μ :=
    L.add (h.integrable μ)
  rw [integral_sub P (integrable_const _),integral_add L (h.integrable μ),← E,
    integral_const,smul_eq_mul,Gap.read_mean]
  ring

theorem zig_pair (e : μ.map Neg.neg = μ) (r t : X) (f g : Test) :
    (∫ z, read (zig f z) r + read (zig g z) t ∂μ) =
      2 * (read (mean μ f) r - μ.real univ * read f r +
           (read (mean μ g) t - μ.real univ * read g t)) := by
  rw [integral_add (zig_ok μ r f) (zig_ok μ t g),zig_int μ e,zig_int μ e,mul_add]

theorem test_mix {h : ℝ → ℝ} (a : Signal h) (b w : ℝ) (m : Factor)
    (e : m.pos.map Neg.neg = m.pos ∧ m.neg.map Neg.neg = m.neg) (f g : Test) :
    2 * dot h (screen b w (mix m f) (mix m g)) =
      (∫ z, dot h (probe b w f g z) ∂m.pos) - ∫ z, dot h (probe b w f g z) ∂m.neg := by
  obtain ⟨r,t,E⟩ := dual a b w
  simp only [probe,E,zig_pair m.pos e.1,zig_pair m.neg e.2,mix,read_sub,read_smul,net]
  ring

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.zig_int
#check @Smooth.test_mix
#print axioms Smooth.zig_int
#print axioms Smooth.test_mix
