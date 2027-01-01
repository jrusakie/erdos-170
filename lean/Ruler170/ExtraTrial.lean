module

public import Ruler170.ExtraResult

/-! Estimación suficiente del exceso con dos coeficientes reales libres. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Extra

def axis (a b : ℝ) : ℝ → ℝ := a • chosen.u + b • chosen.v

def penalty (a b : ℝ) := a^2/0.5 + b^2/0.05

variable {k : Tilt} (p : Profiles k)

def rest (a b : ℝ) (L : Signals) : Signals :=
  fun i ↦ L i - net (p.N i) • axis a b

theorem test {L : Signals} (h : Shares.Valid L) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    4*r*(rate r hr).price chosen L ≤ Shares.power (rest p a b L) + r * penalty a b := by
  have E : r * penalty a b = ∑ i, r * penalty a b * net (p.N i)^2 := by
    rw [← Finset.mul_sum,net_squares,mul_one]
  rw [E,Share.price,Shares.power,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have e := (rate r hr).cost_trial chosen (by norm_num [rate]) (by norm_num [rate])
    (h i) (a * net (p.N i)) (b * net (p.N i))
  have g : L i - (a*net (p.N i)) • chosen.u - (b*net (p.N i)) • chosen.v =
      rest p a b L i := by
    funext x
    simp only [rest,axis,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply (mul_le_mul_of_nonneg_left e (show 0 ≤ 4*r by positivity)).trans_eq
  dsimp only [rate,penalty]
  rw [g]
  field_simp
  ring

def room (t β a b : ℝ) := 4 * cap t * lower t β - cap t/(tier t).1 * penalty a b

theorem projected {u : Front}
    (e : ∀ t ∈ Ico u.b 0.30, ∃ a b,
      Shares.power (rest p a b (curve u p t (trim u t))) ≤ room t u.β a b) :
    Near u p := by
  intro t ht m
  obtain ⟨a,b,c⟩ := e t ht
  have n := m.wpos.trans_le m.weight
  have g := cap_pos m
  have r := rate_pos m
  have q : cap t / toll t ≤ cap t / (tier t).1 :=
    div_le_div_of_nonneg_left g.le m.wpos m.weight
  have z : 0 ≤ penalty a b := by unfold penalty; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*(cap t/toll t) by positivity)
  apply (test p (contour_valid p _ _ _) a b r).trans
  apply (add_le_add c (mul_le_mul_of_nonneg_right q z)).trans_eq
  rw [room,sub_add_cancel]
  field_simp

theorem first_penalty : penalty (9/8) (-11/50) = 3.49925 := by norm_num [penalty]

theorem next_penalty : penalty (13/10) (-1/5) = 4.18 := by norm_num [penalty]

end Extra

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Extra.test
#check @Extra.projected
#check @Extra.first_penalty
#check @Extra.next_penalty
#print axioms Extra.test
#print axioms Extra.projected
#print axioms Extra.first_penalty
#print axioms Extra.next_penalty
