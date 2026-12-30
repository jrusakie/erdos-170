module

public import Ruler170.KernelCells
public import Ruler170.FrequencyForm

/-! # A single spatial identity for the mass, front and clipped density -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Spectral
variable {s : Setting} (u : Smoothed s) {σ : Measure ℝ} [IsFiniteMeasure σ]

def Wave (σ : Measure ℝ) : Prop := ∀ z, read (shift z u.L) s.R = damp σ z

variable {u}

theorem Wave.mass (h : u.Wave σ) : σ.real univ = |read u.L s.R| := by
  have e : shift 0 u.L = u.L := by
    apply Subtype.ext
    funext x
    exact congrArg u.L.val (sub_zero x)
  rw [← e,h 0,damp,wave_zero,mul_zero,exp_zero,one_mul,abs_of_nonneg measureReal_nonneg]

omit [IsFiniteMeasure σ] in
theorem Wave.density (h : u.Wave σ) : u.densityForm = actual s.μ s.b σ := by
  rw [densityForm,u.measure]
  change read u.L (corr s.U s.R) = _
  rw [pairing,← s.U_lift,signed_read,actual,Split.base,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with z
  change Split.density s.μ s.b z * read (shift z u.L) s.R = _
  rw [h z]
  by_cases hz : z ∈ Icc s.b 1
  · rw [indicator_of_mem hz]
  rw [indicator_of_notMem hz,(Split.bounded s.small s.b).off z hz,zero_mul]

omit [IsFiniteMeasure σ] in
theorem Wave.front (h : u.Wave σ) : u.frontForm = shifted s.μ σ := by
  let f := slice s.R u.L
  have P (z : ℝ) : f.val z = damp σ z := h z
  have E : read (rev f) (lift (kernel s.μ)) = read f (lift (kernel s.μ)) := by
    rw [← reverse_read,even_kernel]
  have c : (∫ z, (f.val z + (rev f).val z)/2 ∂kernel s.μ) = read f (lift (kernel s.μ)) := by
    rw [integral_div,integral_add ((good f).integrable _) ((good (rev f)).integrable _),
      ← evaluate,← evaluate,E]
    ring
  change read u.L (corr (lift (kernel s.μ)) s.R) = _
  rw [pairing,← c,shifted]
  apply integral_congr_ae
  filter_upwards with z
  have e : wave σ (-z) = wave σ z := by simp [wave,Harmonic.score]
  change (f.val z + f.val (-z))/2 = _
  rw [P,P,damp,damp,e,cosh_eq,neg_mul,neg_mul,mul_neg,neg_neg]
  ring

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.Wave.front
#print axioms Ruler170.Borel.Smoothed.Wave.density
