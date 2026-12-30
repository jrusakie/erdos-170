module

public import Ruler170.NearBill

/-! Dos integrales de funciones afines de la distancia para todas las varianzas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def ceiling (t : ℝ) : ℝ := if t < 0.2 then 0.239 else 0.54

set_option maxHeartbeats 600000 in
theorem enough {β t : ℝ} (a : -0.004679 ≤ β) (h : t ∈ Ico (0.16019:ℝ) 0.30) :
    ceiling t ≤ Extra.room t β (9/8) (-11/50) := by
  obtain ⟨l,u⟩ := h
  rw [Extra.room,Extra.first_penalty,Extra.cap,Extra.lower]
  unfold tier
  split_ifs <;> dsimp only <;> unfold ceiling <;> split <;> linarith

variable {k : Tilt} (p : Profiles k)

structure LightPair : Prop where
  first : ∑ i, debit 0 (p.N i)^2 ≤ 0.239
  later : ∑ i, debit 1 (p.N i)^2 ≤ 0.54

theorem total (j : LightPair p) (t : ℝ) : ∑ i, debit t (p.N i)^2 ≤ ceiling t := by
  by_cases a : t < 0.2
  · have H : pay t = pay 0 := by
      funext s
      simp only [pay,quota,ite_eq_left a,ite_eq_left (by norm_num : (0:ℝ) < 0.2)]
    rw [ceiling,ite_eq_left a]
    unfold debit
    rw [H]
    exact j.first
  have H : pay t = pay 1 := by
    funext s
    simp only [pay,quota,ite_eq_right a,ite_eq_right (by norm_num : ¬(1:ℝ) < 0.2)]
  rw [ceiling,ite_eq_right a]
  unfold debit
  rw [H]
  exact j.later

theorem one (v : p.Even) {b t : ℝ} {f g : Test} {q : ℝ → ℝ}
    (d : Signal q) (e : Size (q-dir) 0.003) (m : MeanBound b p.width t f g q)
    (i : Fin 2) :
    Spectral.weight (contours p b f g i - net (p.N i) • dir) ≤ debit t (p.N i)^2 := by
  let h := contours p b f g i - net (p.N i) • dir
  have H : Signal h := (contour_valid p _ _ _ i).sub (scaled _ dir_ok)
  have E : 2*Spectral.weight h ≤ 2*√(Spectral.weight h)*debit t (p.N i) := by
    rw [← square,show dot h h = dot h (contours p b f g i - net (p.N i) • dir) from rfl,
      pair_eq p v H dir_ok b f g i,debit,mul_add,square]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    exact add_le_add (read_cost H d e m p.cap (p.fits i).1) (read_cost H d e m p.cap (p.fits i).2)
  change Spectral.weight h ≤ _
  linarith only [sq_nonneg (√(Spectral.weight h) - debit t (p.N i)),E,
    sq_sqrt (Forms.nonnegative h)]

theorem estimate (v : p.Even) (j : LightPair p) {u : Front} {q : ℝ → ℝ}
    (a : 0.16019 ≤ u.b) (l : -0.004679 ≤ u.β) (d : Signal q)
    (e : Size (q-dir) 0.003)
    (h : ∀ t ∈ Ico u.b 0.30, MeanBound u.b p.width t (u.third t - trim u t) (u.fourth t) q) :
    Extra.Near u p := by
  apply Extra.projected
  intro t ht
  exact ⟨9/8,-11/50,(Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    one p v d e (h t ht) i).trans ((total p j t).trans (enough l ⟨a.trans ht.1,ht.2⟩))⟩

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.enough
#check @NearPrice.total
#check @NearPrice.one
#check @NearPrice.estimate
#print axioms NearPrice.enough
#print axioms NearPrice.total
#print axioms NearPrice.one
#print axioms NearPrice.estimate
