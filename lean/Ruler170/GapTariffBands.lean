module

public import Ruler170.GapTariff

/-! Los cinco intervalos de desplazamientos pequeños, incluido el corte exacto de la reserva. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

theorem bands {k : Tilt} {t v : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.05)
    (e : Scaled k v) (l : 0 ≤ v) (h : v ≤ 0.00001622) :
    ∃ a c : ℝ, CrossCap t a c ∧
      0.004416*(0.1475+6*t)^2 ≤ floor t v (moment k) a c + rebate (fee v) t := by
  have x := ht.1.le
  have r : ∀ {a c : ℝ}, CrossCap t a c → large t a c ≤ floor t v (moment k) a c :=
    fun q ↦ large_le x e l h q
  rcases lt_or_ge t 0.02 with b|b
  · rw [rebate,indicator_of_mem (show t ∈ Ioo (0:ℝ) 0.02 from ⟨ht.1,b⟩)]
    have q : CrossCap t 0 91000 := CrossCap.first b.le (by norm_num) (by norm_num) (by norm_num)
    rcases lt_or_ge v (Assembly.cut 358) with j|j
    · rw [fee,ite_eq_right j.not_ge]
      exact ⟨_,_,q,(low_fee x).trans (add_le_add (small_le x e l j) le_rfl)⟩
    rw [fee,ite_eq_left j]
    rcases le_total t 0.01 with p|p
    · have a : CrossCap t 0 52000 := CrossCap.first p (by norm_num) (by norm_num) (by norm_num)
      exact ⟨_,_,a,(high_fee x).trans (add_le_add (r a) le_rfl)⟩
    refine ⟨_,_,q,le_trans ?_ (add_le_add (r q) le_rfl)⟩
    unfold large lower
    linarith only [p,sq_nonneg (t-0.01)]
  rw [rebate,indicator_of_notMem (show t ∉ Ioo (0:ℝ) 0.02 from fun m ↦ m.2.not_ge b)]
  simp only [add_zero]
  rcases le_total t 0.03 with a|a
  · have q : CrossCap t 0 203000 := CrossCap.first a (by norm_num) (by norm_num) (by norm_num)
    refine ⟨_,_,q,le_trans ?_ (r q)⟩
    unfold large lower
    linarith only [b,sq_nonneg (t-0.02)]
  rcases le_total t 0.043 with j|j
  · have q : CrossCap t 0 1600000 := CrossCap.first j (by norm_num) (by norm_num) (by norm_num)
    refine ⟨_,_,q,le_trans ?_ (r q)⟩
    unfold large lower
    linarith only [a,sq_nonneg (t-0.03)]
  have q := CrossCap.last ht.2
  refine ⟨_,_,q,le_trans ?_ (r q)⟩
  unfold large lower
  linarith only [j,sq_nonneg (t-0.043)]

def ShortRates (u : Front) (k : Tilt) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 0.05,
    u.γ*Translation.price t ≤ u.gapValue k t + rebate (fee u.V) t

theorem short_of_floor {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (e : Scaled k u.V) (h : u.V ≤ 0.00001622)
    (b : ∀ t ∈ Ioc (0:ℝ) 0.05, ∀ a c, CrossCap t a c →
      floor t u.V (moment k) a c ≤ u.gapValue k t) : ShortRates u k := by
  intro t ht
  obtain ⟨a,c,j,q⟩ := bands ht e (law_pos d) h
  have w : Translation.price t ≤ (0.1475+6*t)^2 := min_le_left _ _
  exact (mul_le_mul d.gap.2 w (Translation.nonneg t) (by norm_num)).trans
    (q.trans (add_le_add (b t ht a c j) le_rfl))

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.bands
#check @Gap.short_of_floor
#print axioms Gap.bands
#print axioms Gap.short_of_floor
