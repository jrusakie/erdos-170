module

public import Ruler170.InnerBand
public import IntegerSeries
import all Histogram
import all IntegerSeries

/-!
# Keep the interior before paying for the missing bands

The two proofs adapt grid_measure and scan_measure from the printed
listings Histogram and IntegerSeries of the anonymous EPAD submission
v2dery. The source listings are preserved byte for byte before the
documented port. See lean/NOTICE.md. The imports of private declarations
give access to the original proofs of base_dominates and row_le_pairs.
The full repair is intentionally omitted from the conclusion.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section

namespace Ruler170.Bands
open SparseRulers Histogram Ruler170.Dual

theorem grid {ι : Type*} [Fintype ι] {m k q : ℕ} (hm : 0 < m)
    (hk : k < m) (hq : 0 < q) (site : ι → ℕ) (hb : ∀ i, site i < m)
    (hc : ∀ d : ℤ, -(k:ℤ) ≤ d → d ≤ k → q ≤ multiplicity site d) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Guard μ ((k:ℝ)/m) ∧
      μ.real (Set.Icc 0 1) ≤ Fintype.card ι / Real.sqrt ((m:ℝ)*q) ∧
      ∃ u : ℝ≥0, (u:ℝ) = (Real.sqrt ((q:ℝ)*(1/(m:ℝ))))⁻¹ ∧
        μ = u • Histogram.base site (1/(m:ℝ)) := by
  classical
  let h : ℝ := 1/m
  let t := (k:ℝ)*h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : 0 < h := by dsimp [h]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    dsimp [t,h]; rw [mul_one_div, div_lt_one hm']; exact_mod_cast hk
  let u : ℝ≥0 := ⟨(Real.sqrt ((q:ℝ)*h))⁻¹, by positivity⟩
  let g := base site h
  have hbody : Histogram.seg (-t) t ≤ (u • g).conv ((u • g).map Neg.neg) := by
    rw [Measure.map_smul _ measurable_neg.aemeasurable, scale_pair]
    have hscale : (((u*u:ℝ≥0):ℝ≥0∞) * ((q:ℝ≥0∞)*ENNReal.ofReal h)) = 1 := by
      have hrs : ((u:ℝ)*(u:ℝ))*((q:ℝ)*h)=1 := by
        rw [show (u:ℝ) = (Real.sqrt ((q:ℝ)*h))⁻¹ from rfl, ← mul_inv, ← sq, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
      have he := congrArg ENNReal.ofReal hrs
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (u:ℝ)*(u:ℝ)), ENNReal.ofReal_mul u.coe_nonneg,
        ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) q), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.coe_mul] using he
    have hdom := base_dominates site k q h hc
    have hle := (Measure.le_iff.mpr fun E _ ↦ mul_le_mul_right (hdom E) (((u*u:ℝ≥0):ℝ≥0∞)) :
      (((u*u:ℝ≥0):ℝ≥0∞) • (((q:ℝ≥0∞)*ENNReal.ofReal h) • Histogram.seg (-(k:ℝ)*h) t)) ≤
        ((u*u:ℝ≥0):ℝ≥0∞) • g.conv (g.map Neg.neg))
    simpa only [smul_smul, hscale, one_smul, neg_mul, t] using! hle
  have hsup : g (Set.Icc (0:ℝ) 1)ᶜ = 0 := by
    rw [show g = ∑ i, Histogram.strip h (site i) from rfl, _root_.sum_apply]
    refine sum_eq_zero fun i _ ↦ seg_supported (by push_cast; positivity) ?_
    have hx : ((site i:ℝ)+1)*h ≤ 1 := by
      dsimp [h]; rw [mul_one_div, div_le_one hm']; exact_mod_cast hb i
    push_cast
    linarith only [hx]
  have huniv : g.real Set.univ = (Fintype.card ι:ℝ)*h := by
    simp only [measureReal_def, g,base,_root_.sum_apply,Histogram.strip,Histogram.seg,Measure.restrict_apply_univ,
      Real.volume_Icc,add_sub_cancel_left,sum_const,card_univ,nsmul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hh.le]
  have main : (u:ℝ)*((Fintype.card ι:ℝ)*h) = Fintype.card ι / Real.sqrt ((m:ℝ)*q) := by
    rw [show (u:ℝ) = (Real.sqrt ((q:ℝ)*h))⁻¹ from rfl]
    dsimp [h]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    have rpos := Real.sqrt_pos.mpr hq'
    have mpos := Real.sqrt_pos.mpr hm'
    have m2 := Real.sq_sqrt hm'.le
    simp only [Real.sqrt_one]
    field_simp
    nlinarith only [m2]
  have E : (k:ℝ)/m = t := by simp [t,h,div_eq_mul_inv]
  rw [E]
  refine ⟨u • g,inferInstanceAs (IsFiniteMeasure (u • base site h)),⟨?_,ht,ht'.le,?_⟩,?_,u,rfl,rfl⟩
  · simp [hsup]
  · rw [correlation_eq]
    exact hbody
  · apply (measureReal_mono (Set.subset_univ _)).trans
    rw [measureReal_nnreal_smul_apply,huniv,main]

open IntegerSeries

theorem interior {m k K : ℕ} (hm : 0 < m) (hk : k < m)
    (hne : (piAntidiag (univ : Finset (Fin m)) K).Nonempty) (hq : 0 < best m k K) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Guard μ ((k:ℝ)/m) ∧
      μ.real (Set.Icc 0 1) ≤ K/Real.sqrt ((m:ℝ)*best m k K) := by
  classical
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ hne (score k)
  change best m k K=score k a at he
  let f (p : Copies a) := p.1.val
  have hp (d : ℕ) (hd : d ≤ k) : best m k K ≤ Histogram.multiplicity f (d:ℤ) := by
    rw [he]
    exact (inf'_le (row a) (mem_range.mpr (Nat.lt_succ_of_le hd))).trans (row_le_pairs a d)
  have hs (d : ℤ) (h₁ : -(k:ℤ) ≤ d) (h₂ : d ≤ k) : best m k K ≤ Histogram.multiplicity f d := by
    cases d with
    | ofNat d => exact hp d (Int.ofNat_le.mp h₂)
    | negSucc d =>
      change best m k K ≤ Histogram.multiplicity f (-((d+1:ℕ):ℤ))
      rw [Histogram.multiplicity_neg]
      exact hp _ (by omega)
  obtain ⟨μ,hi,hf,hc,_⟩ := grid hm hk hq f (fun i ↦ i.1.isLt) hs
  have card : Fintype.card (Copies a)=K := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using (mem_piAntidiag.mp ha).1
  rw [card] at hc
  exact ⟨μ,hi,hf,hc⟩

/-- The normalization here follows the last step of coefficient_bounds
in the same anonymous listing. -/
theorem sample {t : ℕ} (ht : 2 ≤ t) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∃ r : ℝ,
      Guard μ r ∧ 1-r = (2*(t:ℝ)-1)/(t:ℝ)^3 ∧
      μ.real (Set.Icc 0 1) ≤ 1 / Real.sqrt (coefficient t) := by
  let m := t^3
  let k := m-2*t+1
  let K := t^4
  let b := best m k K
  have hmt : 2*t ≤ m := cube_large ht
  have hT : (1:ℝ)<t := by exact_mod_cast (by omega : 1<t)
  have hz := (coefficient_bounds ht).1
  have hb : 0 < b := by
    by_contra! hn
    rw [show coefficient t=(t:ℝ)^3*(b:ℝ)/(t:ℝ)^8 from rfl, Nat.eq_zero_of_le_zero hn] at hz
    simp at hz
  have hne : (piAntidiag (univ : Finset (Fin m)) K).Nonempty := by
    refine ⟨fun _ ↦ t,?_⟩
    simp [m,K,pow_succ]
  obtain ⟨μ,hi,hg,hc⟩ := interior (by omega : 0<m) (by dsimp [k]; omega : k<m) hne hb
  have hfm : (m:ℝ)=(t:ℝ)^3 := by simp [m]
  have hfk : (k:ℝ)=(t:ℝ)^3-2*t+1 := by simp [k,hfm,Nat.cast_sub hmt]
  have band : 1-(k:ℝ)/m=(2*(t:ℝ)-1)/(t:ℝ)^3 := by rw [hfk,hfm]; field_simp; ring
  have hr : Real.sqrt (coefficient t) = Real.sqrt ((m:ℝ)*b)/(t:ℝ)^4 := by
    change Real.sqrt ((t:ℝ)^3*(b:ℝ)/(t:ℝ)^8)=_
    rw [hfm,show (t:ℝ)^8=((t:ℝ)^4)^2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨μ,hi,_,hg,band,?_⟩
  rw [hr, one_div_div]
  simpa only [K,Nat.cast_pow] using hc

end Ruler170.Bands

#print axioms Ruler170.Bands.interior
#print axioms Ruler170.Bands.sample
