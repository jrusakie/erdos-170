module

public import Ruler170.Prefix
public import Ruler170.Dual
public import Ruler170.SameTerms
public import Ruler170.Availability
public import Ruler170.PointwiseBound
public import Ruler170.ExactBlocks
public import Ruler170.ExactDirect
public import Ruler170.TreePrograms
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Attainment of the variational value (additional 4.36 proof)

The exact series proof needs only an infimum. This supplement proves that
the infimum is a minimum, including for measures with endpoint atoms.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Ruler170.Compactness
open SparseRulers SparseRulers.Reference

private abbrev FM := FiniteMeasure ℝ

/-- Normalize in order to use the product theorem for probabilities. -/
noncomputable def corr (μ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  (μ.mass*μ.mass) • (μ.normalize.prod μ.normalize).toFiniteMeasure.map
    (fun z : ℝ × ℝ ↦ z.1-z.2)

theorem corr_eq (μ : FiniteMeasure ℝ) :
    (corr μ : Measure ℝ) = (μ : Measure ℝ).conv ((μ : Measure ℝ).map (fun x ↦ -x)) := by
  have he : (μ : Measure ℝ) = μ.mass • (μ.normalize : Measure ℝ) :=
    congrArg (fun x : FM ↦ (x : Measure ℝ)) μ.self_eq_mass_smul_normalize
  rw [corr, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map]
  change (μ.mass*μ.mass) • (((μ.normalize : Measure ℝ).prod μ.normalize).map
    (fun z : ℝ × ℝ ↦ z.1-z.2)) = _
  rw [Ruler170.Endpoint.difference_map, he, Measure.map_smul _ measurable_neg.aemeasurable]
  change (((μ.mass*μ.mass:ℝ≥0):ℝ≥0∞) • _) =
    ((μ.mass:ℝ≥0∞) • (μ.normalize : Measure ℝ)).conv
      ((μ.mass:ℝ≥0∞) • (μ.normalize : Measure ℝ).map Neg.neg)
  rw [Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ENNReal.coe_mul]

theorem tendsto_corr {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) :
    ContinuousAt corr μ := by
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto
    (tendsto_id (x := 𝓝 μ)) hm
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (μ.normalize,μ.normalize)).comp
    (hn.prodMk_nhds hn)
  have he := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp hp
  have ht := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ he
    (f := fun z : ℝ × ℝ ↦ z.1-z.2) (by fun_prop)
  have hc := FiniteMeasure.continuous_mass.tendsto μ
  exact (hc.mul hc).smul ht

private theorem supported_mass (μ : FM) (h : (μ : Measure ℝ) (Icc 0 1)ᶜ = 0) :
    (μ.mass : ℝ) = (μ : Measure ℝ).real (Icc 0 1) := by
  have he := measure_add_measure_compl (μ := (μ : Measure ℝ))
    (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [h,add_zero] at he
  rw [measureReal_def,he,← FiniteMeasure.ennreal_mass]
  rfl

theorem dominates {μ : FiniteMeasure ℝ} (hm : μ ≠ 0) {G : Filter (FiniteMeasure ℝ)}
    [G.NeBot] (hG : G ≤ 𝓝 μ) (h : ∀ᶠ (ν : FiniteMeasure ℝ) in G, Feasible (ν : Measure ℝ)) :
    volume.restrict (Icc (-1:ℝ) 1) ≤
      (μ : Measure ℝ).conv ((μ : Measure ℝ).map (fun x ↦ -x)) := by
  let ξ := volume.restrict (Icc (-1:ℝ) 1)
  have hlim : Tendsto corr G (𝓝 (corr μ)) := (tendsto_corr hm).tendsto.mono_left hG
  rw [← corr_eq]
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [hE.measure_eq_iSup_isCompact_of_ne_top (μ := ξ) (measure_ne_top _ _)]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hcomp ↦ ?_
  have hmin : ∀ᶠ ν in G, ξ K ≤ (corr ν : Measure ℝ) K := by
    filter_upwards [h] with ν hν
    rw [corr_eq]
    exact hν.2 K
  exact (le_limsup_of_frequently_le hmin.frequently).trans
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim hcomp.isClosed).trans
      (measure_mono hK))

theorem attained : rulerConstant ∈ feasibleMasses := by
  have near (n : ℕ) : ∃ μ : FM, Feasible (μ : Measure ℝ) ∧
      (μ.mass:ℝ) < rulerConstant + 1 / (n+1:ℝ) := by
    obtain ⟨μ,hm,hf,hc⟩ := exists_nearby_feasible (show 0 < 1 / (n+1:ℝ) by positivity)
    let ν : FM := ⟨μ,hm⟩
    exact ⟨ν,hf,(supported_mass ν hf.1).trans_lt hc⟩
  choose v hv hb using near
  have low (n : ℕ) : rulerConstant ≤ ((v n).mass : ℝ) :=
    (rulerConstant_le_mass (v n) (hv n)).trans_eq (supported_mass _ (hv n).1).symm
  have ht : Tendsto (fun n => ((v n).mass:ℝ)) atTop (𝓝 rulerConstant) := by
    have hu := (tendsto_const_nhds (x := rulerConstant)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu low
      (fun n ↦ (hb n).le)
  let K := Icc (0:ℝ) 1
  let S := {μ : FM | μ.mass ≤ 4 ∧ μ Kᶜ = 0}
  have compact : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_isCompact 4 isCompact_Icc
  have hvS : Filter.map v atTop ≤ 𝓟 S := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in atTop, v n ∈ S
    refine Eventually.of_forall fun n ↦ ⟨?_,((v n).null_iff_toMeasure_null _).mpr (hv n).1⟩
    have hh : 1 / (n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact_mod_cast (show ((v n).mass:ℝ) ≤ 4 by linarith [hb n,coarse_bound])
  obtain ⟨μ,hμ,hcl⟩ := compact.exists_clusterPt hvS
  let G := 𝓝 μ ⊓ Filter.map v atTop
  have : G.NeBot := hcl
  have hG : G ≤ 𝓝 μ := inf_le_left
  have hG' : G ≤ Filter.map v atTop := inf_le_right
  have hm : (μ.mass:ℝ) = rulerConstant := by
    have hx : Tendsto (fun ν : FM ↦ (ν.mass:ℝ)) G (𝓝 rulerConstant) :=
      ((tendsto_map'_iff (f := fun ν : FM ↦ (ν.mass:ℝ)) (g := v)).mpr ht).mono_left hG'
    exact tendsto_nhds_unique
      ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto μ |>.mono_left hG) hx
  have hz : μ ≠ 0 := by
    intro he
    rw [he] at hm
    simp at hm
    linarith [one_le_rulerConstant]
  have hfeas : ∀ᶠ (ν : FM) in G, Feasible (ν : Measure ℝ) := by
    apply Eventually.filter_mono hG'
    exact eventually_map.mpr (Eventually.of_forall hv)
  have support := (μ.null_iff_toMeasure_null _).mp hμ.2
  exact ⟨μ,inferInstance,⟨support,dominates hz hG hfeas⟩,(supported_mass μ support).symm.trans hm⟩
end Ruler170.Compactness

namespace Erdos170
open SparseRulers.Reference

/-- Any profile solving the first equation in this range gives an upper
bound. No existence of a profile or numerical input is assumed by the
unconditional minimum theorem below. -/
theorem erdos170.upper_of_profile {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
    (width : 1-2*b < 2*a^2) : erdos170.answer ≤ a + ∫ x, h x := by
  have := p.finite
  rw [erdos170.answer, Ruler170.value_eq, ← p.mass]
  exact rulerConstant_le_mass _ (p.feasible width)

/-- Conditional identification. The two analytic inputs are separated:
the reference profile gives the upper bound, and localized estimates for
all small feasible measures give the reverse bound. -/
theorem erdos170.identification {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
    (width : 1-2*b < 2*a^2) (hu : a + (∫ x, h x) ≤ 1.56101782110330)
    (localised : Ruler170.Reduction.Localized a b h) :
    erdos170.answer = a + ∫ x, h x := by
  refine le_antisymm (erdos170.upper_of_profile p width) ?_
  rw [erdos170.answer, Ruler170.value_eq]
  obtain ⟨μ, hm, hf, eq⟩ := Ruler170.Compactness.attained
  exact (Ruler170.Reduction.global_conclusion p hu localised hf).1.trans_eq eq

/-- The same conditional conclusion written for the original ruler function. -/
theorem erdos170.limit_of_estimates {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
    (width : 1-2*b < 2*a^2) (hu : a + (∫ x, h x) ≤ 1.56101782110330)
    (localised : Ruler170.Reduction.Localized a b h) :
    Tendsto (fun N => F N / √N) atTop (𝓝 (a + ∫ x, h x)) := by
  rw [← erdos170.identification p width hu localised]
  exact erdos170

/-- Interface with the paper. Given the analytic profile in the indicated
range, its one-sided mass bound and dual certificates below the cutoff,
the original limit, its value, and the complete equality case follow. -/
theorem erdos170.from_certificates {a b : ℝ} {h : ℝ → ℝ} (p : Ruler170.Profile a b h)
    (ha : |a - 0.6266| ≤ 0.017) (hb : 0.160103 ≤ b) (hu : a + (∫ x, h x) ≤ 1.56101782110330)
    (certs : Ruler170.Dual.Certificates a b h) :
    erdos170.answer = a + (∫ x, h x) ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 (a + ∫ x, h x)) ∧
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      a + (∫ x, h x) ≤ μ.real (Icc 0 1) ∧
      (μ.real (Icc 0 1) = a + (∫ x, h x) ↔
       μ = Ruler170.Profile.measure a h ∨
       μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) := by
  have H := Ruler170.Dual.localize p certs
  have width := Ruler170.Profile.window ha hb
  refine ⟨erdos170.identification p width hu H, erdos170.limit_of_estimates p width hu H, ?_⟩
  intro μ hm hf
  exact Ruler170.Reduction.global_conclusion p hu H hf

section Evaluation
open Ruler170.Stationary
variable {h v p : ℝ → ℝ} (tables : Tables h v p)
include tables

/-- Only the fixed table tests are needed for the upper bound. -/
theorem erdos170.equation_upper : erdos170.answer ≤ number := by
  obtain ⟨a,b,f,w,S,H⟩ := tables.select.1
  rw [H]
  exact erdos170.upper_of_profile S.1.profile
    (Ruler170.Profile.window S.1.atom (axis_bounds S.1.start).1)

/-- No global lower-bound assumptions enter this one-sided result. -/
theorem erdos170.hundred_upper {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    erdos170.answer < mass100+1e-100 ∧ erdos170.answer^2 < square100+1e-100 := by
  have P := fine.digits tables.arc
  have U := erdos170.equation_upper tables
  have H : 0 ≤ erdos170.answer := by
    rw [erdos170.answer, Ruler170.value_eq]
    exact zero_le_one.trans SparseRulers.Reference.one_le_rulerConstant
  exact ⟨U.trans_lt P.2.1,(pow_le_pow_left₀ H U 2).trans_lt P.2.2.2⟩

/- The global hypotheses are estimates on the low-mass feasible measures
in either orientation. No premise asserts a minimum or existence of a
nonlinear solution. -/
variable (loc : Ruler170.Branches.Certificate) (blocks : Ruler170.Borel.BlockTests)
include loc blocks

theorem erdos170.by_equations :
    erdos170.answer = number ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 number) ∧
    ∃! c, Value c := by
  obtain ⟨a,b,f,w,S,H⟩ := tables.select.1
  have hu := tables.arc.enclosure.2.1
  rw [H] at hu ⊢
  obtain ⟨same,lim,_⟩ := erdos170.from_certificates S.1.profile S.1.atom
    (axis_bounds S.1.start).1 hu (Ruler170.Borel.pointwise tables loc blocks _ _ _ _ S)
  exact ⟨same,lim,tables.arc.value_unique⟩

theorem erdos170.enclosures :
    |erdos170.answer-printed| < 3.2e-43 ∧
    |erdos170.answer^2-printedSq| < 1.3e-42 := by
  rw [(erdos170.by_equations tables loc blocks).1]
  exact tables.arc.enclosure.2.2

theorem erdos170.hundred {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    Places erdos170.answer := by
  rw [(erdos170.by_equations tables loc blocks).1]
  exact fine.digits tables.arc

open Ruler170.Regroup in
/-- Fixed trial and global tests suffice for this finite check. -/
theorem erdos170.read135 :
    Readout midQ 135 ∧ Ruler170.Arithmetic.u 135 = 67991915388261982330580679735393136622117 := by
  have E := (erdos170.enclosures tables loc blocks).1
  rw [erdos170.answer,Ruler170.value_eq] at E
  exact Ruler170.Regroup.middle E

open Ruler170.Regroup in
/-- A direct evaluation of an original numerator with the fine trial.
The two additional strip tests for the arbitrary precision procedure
are unnecessary for this result. -/
theorem erdos170.read327 {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    Readout fineQ 327 ∧
    Ruler170.Arithmetic.u 327 = 426792170075923653698818836641136994848451629711477249541372188724459890573380764271094044097572329 := by
  have E := erdos170.hundred tables loc blocks fine
  rw [erdos170.answer,Ruler170.value_eq] at E
  exact Ruler170.Regroup.fine E

theorem erdos170.residual_rate {oracle : ℕ → ℝ → ℝ} (ok : Evaluator oracle) (n : ℕ) :
    |output oracle n - erdos170.answer| < (1/2:ℝ)^n := by
  rw [(erdos170.by_equations tables loc blocks).1]
  exact tables.arc.approximate ok n

omit tables in
theorem erdos170.algorithm {H V P : ℝ → ℝ} (trial : Series.Narrow H V P) (n : ℕ) :
    |Series.algorithm H n - erdos170.answer| < (1/2:ℝ)^n := by
  rw [(erdos170.by_equations trial.toTables loc blocks).1]
  exact trial.accuracy n

omit tables in
/-- Signed digits obtained from the fixed trial and the equations.
No input at higher accuracy or auxiliary fine table is needed. -/
theorem erdos170.series_by_equations {H V P : ℝ → ℝ} (trial : Series.Narrow H V P) :
    erdos170.answer = Series.expansion H ∧
    Filter.Tendsto (fun N => F N / √N) atTop (𝓝 (Series.expansion H)) ∧
    (∀ n, -1 ≤ Series.bit H n ∧ Series.bit H n ≤ 1) ∧
    HasSum (Series.summand H) (erdos170.answer - 2) ∧
    Summable (fun n => |Series.summand H n|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, Series.summand H i - erdos170.answer| <
      (2147483649 / 4294967296) / 2^n := by
  obtain ⟨eq,lim,_⟩ := erdos170.by_equations trial.toTables loc blocks
  rw [trial.expansion_eq,eq]
  refine ⟨rfl,lim,trial.ternary,trial.series,trial.series.summable.abs,?_⟩
  intro n
  rw [trial.digits]
  exact trial.error n

omit tables in
/-- The two inequalities, the effective modulus, the two 100-digit
intervals and the equality case under the same pointwise hypotheses. -/
theorem erdos170.analytic_value {H V P : ℝ → ℝ} (trial : Series.Narrow H V P)
    {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    erdos170.answer = number ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 number) ∧
    (∃! c, Value c) ∧ Places number ∧
    (∀ n, |Series.algorithm H n - number| < (1/2:ℝ)^n) ∧
    ∃ a b h w, Solution a b h w ∧ number = mass a h ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        number ≤ μ.real (Icc 0 1) ∧
        (μ.real (Icc 0 1) = number ↔
          μ = Ruler170.Profile.measure a h ∨
          μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) := by
  have T := trial.toTables
  obtain ⟨eq,lim,uniq⟩ := erdos170.by_equations T loc blocks
  obtain ⟨a,b,h,w,S,e⟩ := T.select.1
  refine ⟨eq,lim,uniq,fine.digits T.arc,trial.accuracy,a,b,h,w,S,e,?_⟩
  have ub := T.arc.enclosure.2.1
  rw [e] at ub ⊢
  exact (erdos170.from_certificates S.1.profile S.1.atom
    (axis_bounds S.1.start).1 ub (Ruler170.Borel.pointwise T loc blocks _ _ _ _ S)).2.2

omit tables in
open Ruler170.Regroup in
/-- Evaluate the actual earlier series in blocks of one or two terms.
All arithmetic choices are made from the fixed approximation procedure. -/
theorem erdos170.regroup {H V P : ℝ → ℝ} (trial : Series.Narrow H V P) :
    let A := Series.algorithm H
    Old A erdos170.answer ∧
    (∀ i, integer A i = Series.code H (place A i)) ∧
    (∀ i, block A i = ∑ n ∈ Finset.Ico (place A i) (place A (i+1)), Series.summand H n) ∧
    erdos170.answer = Ruler170.Regroup.sum A ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 (Ruler170.Regroup.sum A)) := by
  let A := Series.algorithm H
  have E := erdos170.algorithm loc blocks trial
  have oldA : Old A erdos170.answer := by
    rw [erdos170.answer,Ruler170.value_eq] at E ⊢
    exact old A E
  obtain ⟨eq,blocks_eq⟩ := same trial A trial.accuracy
  have val : erdos170.answer = Ruler170.Regroup.sum A := by
    rw [Ruler170.Regroup.sum,oldA.series.tsum_eq]
    ring
  exact ⟨oldA,eq,blocks_eq,val,by change Tendsto _ _ (𝓝 (Ruler170.Regroup.sum A))
                                  rw [← val]
                                  exact erdos170⟩

omit tables in
open Ruler170.Balanced in
/-- At every scale the twelve-bit guard gives individual numerators
and digits, with at most one and two omissions per four respectively. -/
theorem erdos170.frequent {H V P : ℝ → ℝ} (trial : Series.Narrow H V P) :
    Reads (readAt (Series.algorithm H)) (fun _ => True) := by
  have E := erdos170.algorithm loc blocks trial
  rw [erdos170.answer,Ruler170.value_eq] at E
  exact Ruler170.Balanced.unbounded E

open Ruler170.Balanced Ruler170.Regroup in
theorem erdos170.individuals {u s : ℝ} {g q : ℝ → ℝ} (fine : Hundred u s g q) :
    Reads (readAt (fun _ => midQ)) (fun n => n ≤ 129) ∧
    Reads (readAt (fun _ => fineQ)) (fun n => n ≤ 321) := by
  have E := (erdos170.enclosures tables loc blocks).1
  have F := erdos170.hundred tables loc blocks fine
  rw [erdos170.answer,Ruler170.value_eq] at E F
  exact ⟨fixed (mid_precision E),fixed (fine_precision F)⟩

end Evaluation

theorem erdos170.minimum : IsLeast feasibleMasses erdos170.answer := by
  rw [erdos170.answer,Ruler170.value_eq]
  refine ⟨Ruler170.Compactness.attained,?_⟩
  rintro _ ⟨μ,hm,hf,rfl⟩
  exact rulerConstant_le_mass μ hf

end Erdos170
#print axioms Erdos170.erdos170.minimum
#print axioms Erdos170.erdos170.series_by_equations
#print axioms Erdos170.erdos170.regroup
#print axioms Erdos170.erdos170.read135
#print axioms Erdos170.erdos170.read327
#print axioms Ruler170.Regroup.six_blocks
#print axioms Ruler170.Balanced.seven
#print axioms Erdos170.erdos170.frequent
#print axioms Erdos170.erdos170.individuals
#print axioms Erdos170.erdos170.analytic_value
#print axioms Erdos170.erdos170.upper_of_profile
#print axioms Erdos170.erdos170.from_certificates
#print axioms Erdos170.erdos170.equation_upper
#print axioms Erdos170.erdos170.by_equations
#print axioms Erdos170.erdos170.enclosures
#print axioms Erdos170.erdos170.hundred
#print axioms Erdos170.erdos170.residual_rate
#print axioms Erdos170.erdos170.hundred_upper
#print axioms Erdos170.erdos170.algorithm
#print axioms Ruler170.Dual.half
#print axioms Ruler170.Dual.discrepancy
#print axioms Ruler170.Dual.kernel_moment
#print axioms Ruler170.Dual.localize
#print axioms Erdos170.erdos170.identification
#print axioms Erdos170.erdos170.limit_of_estimates
#print axioms Ruler170.Reduction.global_conclusion
#print axioms Ruler170.Reduction.estimates_imply_stability
#print axioms Ruler170.Profile.tail_rigidity
#print axioms Ruler170.Endpoint.atom_lower_of_tail
#print axioms Ruler170.Profile.monotone
#print axioms Ruler170.Profile.feasible
#print axioms Ruler170.Endpoint.masses
#print axioms Ruler170.Assembly.from_estimates
#print axioms Ruler170.Rate.accuracy
#print axioms Ruler170.Rate.majorant
#print axioms Ruler170.Identity.assemble
#print axioms Ruler170.Identity.Terms.identity
#print axioms Ruler170.Identity.Terms.cancel
#print axioms Ruler170.Translation.pointwise
#print axioms Ruler170.Translation.integrate
#print axioms Ruler170.Translation.gap
#print axioms Ruler170.Translation.excess

namespace Erdos170

/-! ## Consequences of the two rational trials

The first result needs only the two rational tables. The value also
uses localization and the usual block tests. The last two theorems use
the wider form of those tests with the adjoint recurrence.
-/

open Ruler170.Stationary Ruler170.PolynomialTrial
section RationalInput

variable {d : Main} {e : Fine} (t : d.Tests) (p : e.Tests)

include t p in
theorem erdos170.rational_trials :
    (∃! c, Value c) ∧ Places number ∧
    erdos170.answer ≤ number ∧ erdos170.answer < mass100+1e-100 ∧
    erdos170.answer^2 < square100+1e-100 :=
  ⟨t.table.arc.value_unique,p.promote.digits t.table.arc,
    erdos170.equation_upper t.table,erdos170.hundred_upper t.table p.promote⟩

variable (loc : Ruler170.Branches.Certificate) (blocks : Ruler170.Borel.BlockTests)
include t loc blocks

include p in
theorem erdos170.rational_value :
    erdos170.answer = number ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 number) ∧
    (∃! c, Value c) ∧ Places number ∧
    (∀ n, |Series.algorithm d.h.F n - number| < (1/2:ℝ)^n) ∧
    ∃ a b h w, Solution a b h w ∧ number = mass a h ∧
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
        number ≤ μ.real (Icc 0 1) ∧
        (μ.real (Icc 0 1) = number ↔
          μ = Ruler170.Profile.measure a h ∨
          μ = Ruler170.Reduction.reflect (Ruler170.Profile.measure a h)) :=
  erdos170.analytic_value loc blocks t.promote p.promote

open Ruler170.Regroup in
theorem erdos170.rational_series :
    let A := Series.algorithm d.h.F
    Old A erdos170.answer ∧
    (∀ i, integer A i = Series.code d.h.F (place A i)) ∧
    (∀ i, block A i = ∑ n ∈ Finset.Ico (place A i) (place A (i+1)), Series.summand d.h.F n) ∧
    erdos170.answer = Ruler170.Regroup.sum A ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 (Ruler170.Regroup.sum A)) :=
  erdos170.regroup loc blocks t.promote

end RationalInput

section FastRead
variable {d : Main} {e : Fine} (t : d.Tests) (p : e.Tests)
  (loc : Ruler170.Branches.Certificate) (wide : Ruler170.Borel.WideBlocks)
include t p loc wide

open Ruler170.Bands in
theorem erdos170.old_signs :
    (∀ n ≤ 331, Ruler170.Arithmetic.u n = old n) ∧
    (∀ n < 331, Ruler170.Arithmetic.delta n = (trit n:ℤ)-1) := by
  have P := erdos170.hundred t.table loc wide.full p.promote
  rw [erdos170.answer,Ruler170.value_eq] at P
  have H := all_terms (envelope t.table loc wide) P
  exact ⟨H.1,fun n h => (H.2 n h).trans (trit_eq n h)⟩

open Ruler170.Bands in
theorem erdos170.density_one :
    Reading (read (Series.algorithm d.h.F)) := by
  have P := erdos170.hundred t.table loc wide.full p.promote
  have E := erdos170.algorithm loc wide.full t.promote
  rw [erdos170.answer,Ruler170.value_eq] at P E
  exact reading (envelope t.table loc wide) P E

end FastRead

section Executable
open Ruler170.Exact
variable {d : Main} (checks : d.Core) (identity : d.h = Short.seed.toSpline)
include checks identity

/-- Only the rational core and a check of the actual input are needed
for the computable upper bound and the stationary value. -/
theorem erdos170.executable_upper :
    erdos170.answer ≤ Short.answer ∧ (∃! c, Value c) ∧
    ∀ n : ℕ, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  rw [Short.answer_eq checks identity]
  have C := (Short.narrow checks identity).toTables
  exact ⟨erdos170.equation_upper C,C.arc.value_unique,Short.accuracy checks identity⟩

/-- An alternative interface for the proof of the lower bound. Localization
uses two formal derivations. There is no restriction on the number of probes
and no quantifier over pairs of measures in that input. -/
theorem erdos170.tree_value (trees : Ruler170.Branches.Trees.Programs)
    (blocks : Ruler170.Borel.BlockTests) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - erdos170.answer| < (1/2:ℝ)^n) ∧
    (∀ n, -1 ≤ Short.bit n ∧ Short.bit n ≤ 1) ∧
    HasSum (fun n ↦ (Short.term n:ℝ)) (erdos170.answer - 2) ∧
    Ruler170.Exact.Group.Agreement Short.value erdos170.answer := by
  have C := Short.narrow checks identity
  obtain ⟨a,b,f,w,S,H⟩ := C.toTables.select.1
  have hu := C.toTables.arc.enclosure.2.1
  have J := Ruler170.Borel.pointwise_local C.toTables (fun _ _ hf hc ↦ trees.locate hf hc)
    blocks _ _ _ _ S
  rw [H] at hu
  obtain ⟨eq,lim,_⟩ := erdos170.from_certificates S.1.profile S.1.atom
    (axis_bounds S.1.start).1 hu J
  change erdos170.answer = mass a f at eq
  change Tendsto _ _ (𝓝 (mass a f)) at lim
  rw [← H] at eq lim
  have G : Ruler170.Exact.Group.Agreement Short.value erdos170.answer := by
    rw [erdos170.answer,Ruler170.value_eq] at eq ⊢
    exact Ruler170.Exact.Group.agree _ checks identity eq (Short.accuracy checks identity)
  refine ⟨eq.trans (Short.answer_eq checks identity).symm,?_,?_,?_,?_,G⟩
  · rw [Short.answer_eq checks identity]
    exact lim
  · rw [eq]
    exact Short.accuracy checks identity
  · simp_rw [Short.bit_eq checks identity]
    exact C.ternary
  rw [eq]
  simp_rw [Short.term_eq checks identity]
  exact C.series

variable (loc : Ruler170.Branches.Certificate) (blocks : Ruler170.Borel.BlockTests)
include loc

include blocks in
/-- The arithmetic definitions have no free inputs besides the index.
The equality with the ruler limit is conditional on the displayed tests. -/
theorem erdos170.executable :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    (∀ n : ℕ, |(Short.value n:ℝ) - erdos170.answer| < (1/2:ℝ)^n) ∧
    (∀ n, -1 ≤ Short.bit n ∧ Short.bit n ≤ 1) ∧
    HasSum (fun n ↦ (Short.term n:ℝ)) (erdos170.answer - 2) ∧
    Summable (fun n => |(Short.term n:ℝ)|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, (Short.term i:ℝ) - erdos170.answer| <
      (2147483649 / 4294967296) / 2^n := by
  have C := Short.narrow checks identity
  obtain ⟨eq,lim,_⟩ := erdos170.by_equations C.toTables loc blocks
  rw [Short.answer_eq checks identity,eq]
  simp_rw [Short.bit_eq checks identity,Short.term_eq checks identity]
  exact ⟨True.intro,lim,Short.accuracy checks identity,C.ternary,C.series,C.series.summable.abs,
    fun n ↦ by rw [C.digits]; exact C.error n⟩

include blocks in
theorem erdos170.executable_blocks :
    Ruler170.Exact.Group.Agreement Short.value erdos170.answer := by
  have e := (erdos170.by_equations (Short.narrow checks identity).toTables loc blocks).1
  rw [erdos170.answer,Ruler170.value_eq] at e ⊢
  exact Ruler170.Exact.Group.agree _ checks identity e (Short.accuracy checks identity)

/-- With the inner-band estimates, the same input suffices for individual
readings of the original digits on a set of density one. -/
theorem erdos170.executable_old (wide : Ruler170.Borel.WideBlocks) :
    Ruler170.Exact.Window.Report := by
  have C := Short.narrow checks identity
  have e := (erdos170.by_equations C.toTables loc wide.full).1
  rw [erdos170.answer,Ruler170.value_eq] at e
  apply Ruler170.Exact.Window.proof _ _ (Ruler170.Bands.envelope C.toTables loc wide)
  · rw [e,Short.shortcut checks identity]
    exact short_bound C
  · rw [e]
    exact Short.accuracy checks identity

end Executable
end Erdos170

#print axioms Erdos170.erdos170.rational_trials
#print axioms Erdos170.erdos170.rational_value
#print axioms Erdos170.erdos170.rational_series
#print axioms Erdos170.erdos170.old_signs
#print axioms Erdos170.erdos170.density_one
#print axioms Erdos170.erdos170.tree_value
#print axioms Erdos170.erdos170.executable_upper
#print axioms Erdos170.erdos170.executable
#print axioms Erdos170.erdos170.executable_blocks
#print axioms Erdos170.erdos170.executable_old
