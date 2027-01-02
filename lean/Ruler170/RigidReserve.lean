module

public import Ruler170.TinyResult
import all Ruler170.DriftTransport

/-! Margen estricto en las dos tarifas. Sirve también para la ley puntual. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine.Spill.Reserve
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace
open Ruler170.Localization.Drift IntegerAxes Smooth

theorem pay_strong {v β : ℝ} (h : v ∈ Icc (0:ℝ) 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + (0.1*v + 0.000001*(v + β^2)) +
      (rootRate v + |β| * 0.095 + β^2*30)^2/0.0584072 ≤ tariff v β := by
  have n := h.1
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  unfold rootRate tariff basic linearRate
  by_cases a : short v
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left a]
    have w : √v ≤ 0.00015 := sqrt_le_iff.mpr ⟨by norm_num,
      le_trans a (by norm_num [Assembly.cut])⟩
    have e := narrow (sqrt_nonneg _) w (abs_nonneg _) b
    rw [sq_sqrt n,sq_abs] at e
    linarith only [e,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β,mul_nonneg (abs_nonneg β) n]
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right a]
  have w : √v ≤ 0.004028 := sqrt_le_iff.mpr ⟨by norm_num,h.2.trans (by norm_num)⟩
  have e := rectangle (sqrt_nonneg _) w (abs_nonneg _) b
  rw [sq_sqrt n,sq_abs] at e
  linarith only [e,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β,mul_nonneg (abs_nonneg β) n]

/-- Para la ley puntual se pueden usar las mismas cotas que en la franja pequeña. -/
theorem atom_checks :
    Budget Zero.tilt 0 ∧ Zero.profiles.Even ∧ LossCap Zero.profiles 0 (0.1*0) ∧
    Law.Ready Zero.tilt 0 ∧ LightProfile Zero.profiles ∧ NearPrice.LightPair Zero.profiles := by
  refine ⟨⟨?_,?_⟩, Zero.admissible.1, ?_, Or.inl (by norm_num), ?_, ⟨?_,?_⟩⟩
  · simp [Gap.moment,Zero.tilt]
  · simp [mFour,Zero.tilt]
  · intro t
    simp [deficit,flat,Spectral.base,span,min_eq_left (show 0 ≤ π/2 by positivity)]
  · norm_num [LightProfile,Fin.sum_univ_two,duty,Smooth.bill,Zero.profiles,Zero.N,Zero.atom,Zero.empty]
  all_goals norm_num [Fin.sum_univ_two,NearPrice.debit,NearPrice.pay,NearPrice.quota,
    Zero.profiles,Zero.N,Zero.atom,Zero.empty]

theorem closed_filters (v : ℝ) (hv : v ∈ Icc (0:ℝ) 0.00001622) :
    ∃ (k : Tilt) (p : Profiles k), Budget k v ∧ p.Even ∧ LossCap p v (0.1*v) ∧
      Law.Ready k v ∧ LightProfile p ∧ NearPrice.LightPair p ∧
      (v = 0 → k.H = Measure.dirac 0) := by
  rcases hv.1.eq_or_lt with e|e
  · subst v
    obtain ⟨a,b,c,d,f,g⟩ := atom_checks
    exact ⟨_,_,a,b,c,d,f,g,fun _ ↦ rfl⟩
  obtain ⟨k,p,a,b,c,d,f,g⟩ := FinitePoly.Tiny.all_filters v ⟨e,hv.2⟩
  exact ⟨k,p,a,b,c,d,f,g,fun h ↦ (e.ne' h).elim⟩

#check @pay_strong
#check @closed_filters
#print axioms pay_strong
#print axioms atom_checks
#print axioms closed_filters

end Ruler170.Affine.Spill.Reserve
