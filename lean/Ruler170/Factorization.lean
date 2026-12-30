module

public import Ruler170.Filtering

/-!
# The kernel condition independent of the residual

Each of the two measures below is a difference of finite positive
measures. Include the square root of the mixture weight and the tilt
in that difference. No positivity of an individual component is used.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral

structure Factor where
  pos : Measure ℝ
  neg : Measure ℝ
  p : IsFiniteMeasure pos
  n : IsFiniteMeasure neg

attribute [instance] Factor.p Factor.n

def Factor.apply (m : Factor) (f : ℝ → ℝ) := spread m.pos f - spread m.neg f

def against (μ ν : Measure ℝ) (g : ℝ → ℝ) := ∫ a, ∫ b, g (a-b) ∂ν ∂μ

def Factor.pairing (m : Factor) (g : ℝ → ℝ) :=
  against m.pos m.pos g - against m.pos m.neg g -
    (against m.neg m.pos g - against m.neg m.neg g)

abbrev Factors := Fin 2 → Factor

def products (M : Factors) (f : ℝ → ℝ) : Signals := fun i ↦ (M i).apply f

def Matches (M : Factors) (H : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g →
    (∫ y, exp (-2*y)*g y ∂H) = ∑ i, (M i).pairing g

variable {f g v : ℝ → ℝ}

theorem Signal.apply (h : Signal f) (m : Factor) : Signal (m.apply f) :=
  (h.smeared m.pos).sub (h.smeared m.neg)

theorem Signal.diff_right (h : Signal f) (p : Signal g) (q : Signal v) (z : ℝ) :
    overlap f (g-v) z = overlap f g z - overlap f v z := by
  simp only [overlap,Pi.sub_apply,mul_sub]
  rw [integral_sub (h.product p.good _) (h.product q.good _)]

theorem Signal.diff_left (h : Signal f) (p : Signal g) (q : Signal v) (z : ℝ) :
    overlap (g-v) f z = overlap g f z - overlap v f z := by
  rw [overlap_swap,h.diff_right p q,overlap_swap g,overlap_swap v]

theorem Signal.double (h : Signal f) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (z : ℝ) : overlap (spread μ f) (spread ν f) z =
    against μ ν (fun y ↦ autocorr f (z+y)) := by
  rw [h.left μ (h.smeared ν)]
  apply integral_congr_ae
  filter_upwards with a
  rw [h.right ν h.good]
  simp only [overlap,autocorr,add_sub_assoc]

theorem Signal.square (h : Signal f) (m : Factor) (z : ℝ) :
    autocorr (m.apply f) z = m.pairing (fun y ↦ autocorr f (z+y)) := by
  change overlap (m.apply f) (m.apply f) z = _
  have P := h.smeared m.pos
  have N := h.smeared m.neg
  rw [Factor.apply,(P.sub N).diff_left P N,P.diff_right P N,N.diff_right P N,
      h.double,h.double,h.double,h.double]
  rfl

theorem Matches.correlation {M : Factors} {H : Measure ℝ} (k : Matches M H) (h : Signal f)
    (c : Continuous (autocorr f)) (z : ℝ) :
    (∫ y, exp (-2*y)*autocorr f (z+y) ∂H) = ∑ i, autocorr (products M f i) z := by
  rw [k (fun y ↦ autocorr f (z+y)) (c.comp (continuous_const.add continuous_id))]
  exact Finset.sum_congr rfl fun i _ ↦ (h.square (M i) z).symm

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Matches.correlation
