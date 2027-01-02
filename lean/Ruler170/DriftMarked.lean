module

public import Ruler170.DriftTen
public import Ruler170.GramChosen

/-! Contradicción estricta en la propia medida de masa exacta, antes de retirar ningún átomo. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Localization.Drift
open SparseRulers Ruler170.Windows Ruler170.Reduction Ruler170.Harmonic

open Ruler170.Dual Ruler170.Borel Ruler170.Branches Laplace Laplace.Extra

structure Marked (C : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Prop where
  feasible : Feasible μ
  mass : μ.real (Icc 0 1) = C
  cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  small : 0 < μ {0.01}
  middle : 0 < μ {1/2}
  left : LeftMass μ
  angle : Land μ ⟨18,2200,3000⟩
  turn : InArc μ ⟨30,2023,3523⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C b : ℝ}

theorem mark_counterexample (cut : C^2 ≤ 2.43677664)
    (hf : Feasible μ) (bad : μ.real (Icc 0 1) < C) :
    ∃ (ν : Measure ℝ) (_ : IsFiniteMeasure ν), Marked C ν := by
  obtain ⟨η,fin,h,l,r,_,lt⟩ := perturb hf bad
  have hc := (pow_le_pow_left₀ measureReal_nonneg lt.le 2).trans cut
  have orient : ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ Feasible ρ ∧
      ρ.real (Icc 0 1) < C ∧ LeftMass ρ ∧ 0 < ρ {0.01} := by
    rcases Trees.RootArc.endpoint h hc with a|a
    · exact ⟨η,fin,h,lt,a,l⟩
    refine ⟨reflect η,inferInstance,reflect_feasible h,by rwa [mass_reflect],?_,reflect_atom r⟩
    apply (exchange η).mp
    rwa [RightMass,show (1:ℝ)-0.1 = 0.9 by norm_num]
  obtain ⟨ρ,i,f,u,ll,x⟩ := orient
  obtain ⟨ν,j,g,sub,_,eq,m⟩ := complete_mass f u
  have L : LeftMass ν := LE.le.trans ll (Bands.smaller sub _)
  have hc' : (ν.real (Icc 0 1))^2 ≤ 2.43677664 := by rwa [eq]
  exact ⟨ν,j,g,eq,hc',x.trans_le (sub _),m,L,first18 g hc' L,hull30 g hc' L⟩

/-- La parte absolutamente continua del cruce no absorbe átomos. -/
theorem atom_overflow (x : 0 < μ {0.01}) (m : 0 < μ {1/2}) (hb : b ≤ 0.49) :
    0 < overflow μ b {0.49} := by
  have L : 0 < μ.restrict (Ico 0 (1/20)) {0.01} := by
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr (by norm_num))]
    exact x
  have R : 0 < μ.restrict (Icc (1/20) 1) {1/2} := by
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr (by norm_num))]
    exact m
  have z : 0 < cross μ {0.49} := by
    rw [cross,map_apply (by fun_prop) (measurableSet_singleton _)]
    have t := pos_iff_ne_zero.mpr (mul_ne_zero L.ne' R.ne')
    rw [← Measure.prod_prod] at t
    refine t.trans_le (measure_mono ?_)
    rintro ⟨a,c⟩ ⟨ha,hc⟩
    change a = 0.01 at ha
    change c = 1/2 at hc
    change c-a = 0.49
    linarith only [ha,hc]
  have e : clipped μ b {0.49} = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact ((clipping μ b).2 _).trans ((restrict_le_self _).trans
      (measure_singleton (0.49:ℝ)).le)
  have k := congrArg (fun ν : Measure ℝ ↦ ν {0.49}) (clipping μ b).1
  rw [add_apply,e,zero_add,Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr (show (0.49:ℝ) ∈ Icc b 1 from ⟨hb,by norm_num⟩))] at k
  rw [k]
  exact z

variable {s : Setting}

theorem Marked.positive (g : Marked C s.μ) : 0 < s.z := by
  have b : s.b ≤ 0.160297 := s.sol.1.start.2
  have v := atom_overflow (b := s.b) g.small g.middle (by linarith only [b])
  have t := v.trans_le (measure_mono (subset_univ _))
  exact div_pos (ENNReal.toReal_pos t.ne' (measure_ne_top _ _)) s.small

theorem Marked.negative (g : Marked s.m s.μ) (u : Smoothed s) : u.B+u.G+u.E < 0 := by
  have j : s.J = 0 := sub_eq_zero.mpr g.mass
  have h := u.upper g.feasible
  rw [j,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at h
  have z := div_pos (sq_pos_of_pos (Marked.positive (s := s) g))
    (mul_pos (by norm_num : (0:ℝ) < 2) (mass_pos s.sol.1.profile))
  change 0 < s.z^2/(2*s.m) at z
  linarith only [h,z]

end Ruler170.Localization.Drift
open Ruler170.Localization.Drift
#check @mark_counterexample
#check @atom_overflow
#check @Marked.negative
#print axioms mark_counterexample
#print axioms atom_overflow
#print axioms Marked.negative
