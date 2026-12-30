module

public import Ruler170.ShareSum

/-!
# Factoring the pairing with a bounded Borel function

The second function can include a constant or a step. Only the
first function has to be integrable for Lebesgue measure.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

variable {f g : ℝ → ℝ} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem spread_good (a : Good g) : Good (spread μ g) := by
  let q : Test := ⟨g,a⟩
  have E : spread μ g = (mean μ q).val := funext fun x ↦ (mean_apply μ q x).symm
  exact E.symm ▸ good (mean μ q)

theorem filtered (m : Factor) (a : Good g) : Good (m.apply g) :=
  (spread_good m.pos a).sub (spread_good m.neg a)

theorem overlap_good (a : Integrable f) (b : Good g) : Good (overlap f g) := by
  let q : Test := ⟨g,b⟩
  have e : overlap f g = (slice (signed f a) q).val ∘ Neg.neg := by
    funext z
    change _ = read (shift (-z) q) (signed f a)
    rw [signed_read]
    change _ = ∫ t, f t * g (t - -z)
    simp only [sub_neg_eq_add,overlap]
  rw [e]
  exact (good _).comp measurable_neg

theorem left_dot (a : Signal f) (b : Good g) :
    dot (spread μ f) g = ∫ y, overlap f g y ∂μ := by
  obtain ⟨C,c⟩ := b.bdd
  have I : Integrable (Function.uncurry (fun t y ↦ f (t-y) * g t)) (volume.prod μ) :=
    (a.join μ).mul_bdd (c := C) (b.meas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (c z.1))
  simp only [dot,spread,← integral_mul_const]
  rw [integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards with y
  unfold overlap
  rw [← integral_sub_right_eq_self (fun x ↦ f x * g (x+y)) y]
  simp only [sub_add_cancel]

theorem double_dot (a : Signal f) (b : Good g) :
    dot (spread μ f) (spread ν g) = against μ ν (overlap f g) := by
  rw [left_dot μ a (spread_good ν b)]
  exact integral_congr_ae (ae_of_all _ (fun y ↦ a.right ν b y))

def cross (m n : Factor) (g : ℝ → ℝ) :=
  against m.pos n.pos g - against m.pos n.neg g -
    (against m.neg n.pos g - against m.neg n.neg g)

theorem factor_dot (m n : Factor) (a : Signal f) (b : Good g) :
    dot (m.apply f) (n.apply g) = cross m n (overlap f g) := by
  have D {u v w : ℝ → ℝ} (l : Signal u) (r : Good v) (s : Good w) :
      dot u (v-w) = dot u v - dot u w := by
    simp only [dot,Pi.sub_apply,mul_sub]
    rw [integral_sub (Borel.product l.first ⟨v,r⟩) (Borel.product l.first ⟨w,s⟩)]
  have l := a.smeared m.pos
  have r := a.smeared m.neg
  have s := filtered n b
  have E : dot (m.apply f) (n.apply g) =
      dot (spread m.pos f) (n.apply g) - dot (spread m.neg f) (n.apply g) := by
    simp only [dot,Factor.apply,Pi.sub_apply,sub_mul]
    exact integral_sub (Borel.product l.first ⟨n.apply g,s⟩)
        (Borel.product r.first ⟨n.apply g,s⟩)
  rw [E,Factor.apply,D l (spread_good _ b) (spread_good _ b),
    D r (spread_good _ b) (spread_good _ b),double_dot _ _ a b,
    double_dot _ _ a b,double_dot _ _ a b,double_dot _ _ a b]
  rfl

end Ruler170.Shares
#print axioms Ruler170.Shares.factor_dot
