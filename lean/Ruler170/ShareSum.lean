module

public import Ruler170.ShareCost

/-!
# Mixtures and the scalar bound at every point

In both arguments of the pairing each component carries the square
root of its mixture weight. A zero component can be left in place.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def Valid (F : Signals) := ∀ i, Signal (F i)
def power (F : Signals) := ∑ i, Spectral.weight (F i)
def projected (u : ℝ → ℝ) (F : Signals) := ∑ i, dot u (F i) ^ 2
def pairing (F L : Signals) := ∑ i, dot (F i) (L i)

theorem projection_pos (u : ℝ → ℝ) (F : Signals) : 0 ≤ projected u F :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem power_pos (F : Signals) : 0 ≤ power F :=
  Finset.sum_nonneg fun i _ ↦ (dot_nonneg _).trans_eq (square (F i))

namespace Share
variable (p : Share) (A : Axes) {F L : Signals}

def joint (F : Signals) := p.r*power F + p.x*projected A.u F + p.y*projected A.v F
def price (L : Signals) := ∑ i, p.cost A (L i)

theorem sum (a : Valid F) (b : Valid L) (t : ℝ) :
    0 ≤ p.joint A F + t*pairing F L + t^2*p.price A L := by
  have E := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ p.one A (a i) (b i) t
  simpa only [joint,power,projected,pairing,price,spend,Finset.sum_add_distrib,← Finset.mul_sum] using E

theorem comparison (a : Valid F) (b : Valid L) {c : ℝ} (hc : 0 < c)
    (bound : p.price A L ≤ c) : pairing F L ^ 2 ≤ 4*p.joint A F*c := by
  let t := -(pairing F L)/(2*c)
  have E := (p.sum A a b t).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left bound (sq_nonneg t)) _)
  have I : t*(2*c) = -pairing F L := div_mul_cancel₀ _ (by positivity)
  have e : 0 ≤ (p.joint A F + t*pairing F L + t^2*c)*(4*c) :=
    mul_nonneg E (by positivity)
  linarith only [e,congrArg (fun u ↦ u^2) I,congrArg (fun u ↦ 2*pairing F L*u) I]

theorem lower (a : Valid F) (b : Valid L) {c : ℝ} (hc : 0 < c)
    (bound : p.price A L ≤ c) : -√(4*p.joint A F*c) ≤ pairing F L :=
  neg_le.mpr (le_sqrt_of_sq_le (by rw [neg_sq]; exact p.comparison A a b hc bound))

theorem cost_scale (f : ℝ → ℝ) (r : ℝ) :
    p.cost A (r • f) = r^2*p.cost A f := by
  have E : A.away (r • f) = r • A.away f := by
    rw [Axes.away,Axes.away,dot_mul,dot_mul,smul_sub,smul_sub,smul_smul,smul_smul]
  rw [cost,cost,E,dot_mul,dot_mul,← square,← square,dot_mul,mul_dot]
  ring

theorem mixture (L : Signals) (w : Fin 2 → ℝ) (n : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    {c : ℝ} (k : ∀ i, p.cost A (L i) ≤ c) :
    p.price A (fun i ↦ √(w i) • L i) ≤ c := by
  have J := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ mul_le_mul_of_nonneg_left (k i) (n i)
  rw [← Finset.sum_mul,h,one_mul] at J
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [p.cost_scale,sq_sqrt (n i)])) J

end Share
end Ruler170.Shares
#print axioms Ruler170.Shares.Share.comparison
