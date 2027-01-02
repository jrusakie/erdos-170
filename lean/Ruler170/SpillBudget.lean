module

public import Ruler170.DriftTransport
import all Ruler170.DriftTransport

/-! El mismo presupuesto de Fourier aplicado dos veces a la masa sobrante. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

/-- Se usa la pérdida real de cada desplazamiento, incluidos los átomos. -/
def toll (t : ℝ) : ℝ := 538.5 * Harmonic.loss Harmonic.freq t

def test : Test := ⟨toll,(Harmonic.good_loss Harmonic.freq).smul 538.5⟩

theorem toll_lower {t : ℝ} (a : t ∈ Icc (0.16019:ℝ) 1) : 133.54 ≤ toll t := by
  unfold toll
  linarith only [loss_support a]

variable {s : Setting} {C : ℝ}

theorem paid (s : Setting) (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ) :
    read test s.E ≤ 1 := by
  have a := spill_power g.feasible s.b_pos
  rw [Setting.E,(read _).map_smul,smul_eq_mul,evaluate,one_div,inv_mul_eq_div,
    div_le_iff₀ s.a_pos]
  change (∫ t, 538.5 * Harmonic.loss Harmonic.freq t ∂Dual.overflow s.μ s.b) ≤ 1 * Reduction.initial s.μ
  rw [integral_const_mul]
  linarith only [a,g.cut,d.low,Harmonic.bounds.1,Harmonic.power_nonneg s.μ Harmonic.freq]

/-- No se pide una selección medible de los testigos de las tarifas. -/
theorem integrate (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ)
    {f : Test} {a : ℝ} (n : 0 ≤ a)
    (h : ∀ t ∈ Icc s.b 1, -(toll t * a) ≤ f.val t) : -a ≤ read f s.E := by
  have k : read ((-a) • test) s.E ≤ read f s.E := by
    apply excess_mono
    intro t ht
    change -a * toll t ≤ f.val t
    linarith only [h t ht]
  rw [read_smul] at k
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (paid s g d) n]) k

/-- La pérdida por las dos interacciones de un exceso en t se cobra
con el peso de Fourier del segundo punto, antes de integrar en t. -/
def Interaction (u : Front) (k : Tilt) (t a : ℝ) :=
  0 ≤ a ∧ ∀ x ∈ Icc u.b 1,
    (1/2:ℝ)*(u.U k).val (t-x) + (u.loss k).val (x-t) ≤ toll x * a

theorem interaction (g : Marked C s.μ) (d : LocalBounds s.a s.b s.μ) (w : Corners s)
    {k : Tilt} {t a : ℝ} (h : Interaction (front s w) k t a) :
    let u := s.tests_core_five d k w;
    -a ≤ (slice s.E u.g).val t - 1/2*(right s.E u.W).val t := by
  let u := s.tests_core_five d k w
  have b : -a ≤ read (shift t u.g - (1/2:ℝ) • mirrorAt t u.W) s.E := by
    apply integrate g d h.1
    intro x hx
    have H := h.2 x hx
    change 1/2*(mean k.K w.W).val (t-x) +
      ((lowerPhi s k).val (x-t) - s.β * (mean k.K w.Y).val (x-t)) ≤ _ at H
    rw [sub_val,scale_val,mirrorAt_apply]
    change _ ≤ (mean k.H s.sourceTest).val (x-t) + s.β * (mean k.K w.Y).val (x-t) -
      1/2*(mean k.K w.W).val (t-x)
    linarith only [H,(Shares.phi s k (x-t)).1]
  rw [read_sub,read_smul,left_read,right_read] at b
  exact b

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @toll_lower
#check @paid
#check @integrate
#check @interaction
#print axioms toll_lower
#print axioms paid
#print axioms integrate
#print axioms interaction
