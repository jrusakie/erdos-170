module

public import Ruler170.Centre
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transposition and the triangular correlation estimate

In the two mixed terms a positive-lag test counts at most one orientation
of an ordered pair. This avoids an unnecessary factor of two. No differentiability
or pointwise continuity is needed for the Fubini identities.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

def size (f : ℝ → ℝ) : ℝ := ∫ x, |f x|
def pair (w f : ℝ → ℝ) : ℝ := ∫ x, w x * f x
def triple (w f g : ℝ → ℝ) : ℝ := pair w (corr f g)
def symm (w f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t, w t * (f (x-t) + f (x+t))
def adj (a : ℝ) (f w : ℝ → ℝ) (x : ℝ) := a*w x + symm w f x

variable {s r b a : ℝ} {w f g v : ℝ → ℝ}

theorem size_nonneg (f : ℝ → ℝ) : 0 ≤ size f := integral_nonneg fun _ ↦ abs_nonneg _

theorem pair_left (hw : Integrable w) {M : ℝ} (h : ∀ t, |f t| ≤ M) :
    |pair w f| ≤ size w * M := by
  unfold pair size
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hw.abs.mul_const M) (Eventually.of_forall fun x ↦ ?_)).trans
  · rw [integral_mul_const]
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem pair_swap (w f : ℝ → ℝ) : pair w f = pair f w := by
  unfold pair
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem pair_right (hf : Integrable f) {M : ℝ} (h : ∀ t, |w t| ≤ M) :
    |pair w f| ≤ M * size f := by rw [pair_swap,mul_comm]; exact pair_left hf h

theorem pair_sub (hf : Integrable (fun t ↦ w t * f t)) (hg : Integrable (fun t ↦ w t * g t)) :
    pair w (f-g) = pair w f - pair w g := by
  unfold pair
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub hf hg]

theorem pair_add (hf : Integrable (fun t ↦ w t * f t)) (hg : Integrable (fun t ↦ w t * g t)) :
    pair w (f+g) = pair w f + pair w g := by
  unfold pair
  simp only [Pi.add_apply,mul_add]
  rw [integral_add hf hg]

theorem pair_smul (x : ℝ) : pair w (x • f) = x * pair w f := by
  unfold pair
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) x, integral_const_mul]

namespace Piece

theorem extend (hf : Piece s f) (hr : r ≤ s) : Piece r f :=
  ⟨hf.meas,hf.bdd,fun t ht ↦ hf.off t (fun h ↦ ht ⟨hr.trans h.1,h.2⟩)⟩

theorem absolute (hf : Piece s f) : Piece s (fun t ↦ |f t|) := by
  obtain ⟨K,hK⟩ := hf.bdd
  refine ⟨(continuous_abs.measurable.comp hf.meas),⟨K,fun t ↦ by rw [abs_abs]; exact hK t⟩,?_⟩
  exact fun t ht ↦ by rw [hf.off t ht,abs_zero]

theorem size_le (hf : Piece s f) (hs : s ∈ axis)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ t, |f t| ≤ C) : size f ≤ 0.84*C :=
  (le_abs_self _).trans (hf.absolute.integral_le hs hc (fun t ↦ by rw [abs_abs]; exact h t))

theorem pair_int (hf : Piece s f) (hg : Integrable g) :
    Integrable (fun t ↦ f t * g t) := by simpa using hf.product hg 0

theorem corr_size (_hg : Piece s g) {K : ℝ} (hk : ∀ t, |g t| ≤ K)
    (hf : Integrable f) (t : ℝ) : |corr f g t| ≤ size f*K :=
  pair_left (f := fun z ↦ g (z+t)) hf (fun z ↦ hk (z+t))

theorem triple_int (hw : Piece s w) (hf : Piece r f) (hg : Piece b g) :
    Integrable (fun t ↦ w t * corr f g t) := by
  obtain ⟨K,hK⟩ := hg.bdd
  refine hw.integrable.mul_bdd (c := size f*K)
    (hf.continuous_corr hg.integrable).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hg.corr_size hK hf.integrable t

private theorem product_int (hw : Piece s w) (hf : Piece r f) (hg : Piece b g)
    {T : ℝ × ℝ → ℝ} (hT : Measurable T) :
    Integrable (fun z : ℝ × ℝ ↦ w z.1 * (f z.2 * g (T z))) (volume.prod volume) := by
  obtain ⟨K,_,hK⟩ := hg.bound
  simp only [← mul_assoc]
  exact (hw.integrable.mul_prod hf.integrable).mul_bdd (c := K)
    (hg.meas.comp hT).aestronglyMeasurable (Eventually.of_forall fun _ ↦ hK _)

theorem change (hw : Piece s w) (hf : Piece r f) (hg : Piece b g) :
    triple w f g = ∫ z : ℝ × ℝ, f z.1 * g z.2 * w (z.2-z.1) ∂volume.prod volume := by
  have H := hw.product_int hf hg (T := fun z ↦ z.2+z.1) (by fun_prop)
  have J := hf.product_int hg hw (T := fun z ↦ z.2-z.1) (by fun_prop)
  simp only [← mul_assoc] at J
  rw [integral_prod _ J]
  unfold triple pair corr
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap H]
  congr 1
  funext x
  rw [← integral_add_left_eq_self (fun y ↦ f x * g y * w (y-x)) x]
  simp only [add_sub_cancel_left,mul_comm (w _)]

theorem mixed (hw : Piece s w) (hs : 0 < s) {M : ℝ} (hm : ∀ t, |w t| ≤ M)
    (hf : Piece r f) (hg : Piece b g) :
    |triple w f g + triple w g f| ≤ M*(size f*size g) := by
  have H := hf.product_int hg hw (T := fun z ↦ z.2-z.1) (by fun_prop)
  have J := hf.product_int hg hw (T := fun z ↦ z.1-z.2) (by fun_prop)
  simp only [← mul_assoc] at H J
  rw [hw.change hf hg,hw.change hg hf,← integral_prod_swap
    (fun z : ℝ × ℝ ↦ g z.1 * f z.2 * w (z.2-z.1))]
  simp only [Prod.fst_swap,Prod.snd_swap,mul_comm (g _) (f _)]
  rw [← integral_add H J,← Real.norm_eq_abs]
  have upper : Integrable (fun z : ℝ × ℝ ↦ M*(|f z.1| * |g z.2|)) (volume.prod volume) :=
    (hf.integrable.abs.mul_prod hg.integrable.abs).const_mul M
  refine (norm_integral_le_of_norm_le upper (Eventually.of_forall fun z ↦ ?_)).trans ?_
  · have K : |w (z.2-z.1) + w (z.1-z.2)| ≤ M := by
      rcases le_total z.1 z.2 with he | he
      · rw [hw.off (z.1-z.2) (fun h ↦ by linarith [h.1]),add_zero]; exact hm _
      · rw [hw.off (z.2-z.1) (fun h ↦ by linarith [h.1]),zero_add]; exact hm _
    rw [← mul_add,Real.norm_eq_abs,abs_mul,abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left K (by positivity)
  · rw [integral_const_mul,integral_prod_mul (fun x ↦ |f x|) (fun x ↦ |g x|)]
    exact le_rfl

theorem kernel_int (hw : Piece s w) (hf : Piece r f) (x : ℝ) :
    Integrable (fun t ↦ w t * (f (x-t) + f (x+t))) := by
  obtain ⟨K,_,hK⟩ := hf.bound
  have H := hf.meas
  refine hw.integrable.mul_bdd (c := K+K) (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  exact (norm_add_le _ _).trans (add_le_add (hK _) (hK _))

theorem linear_int (hw : Piece s w) (hf : Piece r f) (hv : Piece b v) (a : ℝ) :
    Integrable (fun t ↦ w t * linear a f v t) := by
  unfold linear
  simp only [mul_add,mul_left_comm (w _) a]
  exact (((hw.pair_int hv.integrable).const_mul a).add
    (hw.triple_int hf hv)).add (hw.triple_int hv hf)

theorem pair_linear (hw : Piece s w) (hf : Piece r f) (hv : Piece b v) (a : ℝ) :
    pair w (linear a f v) = a * pair w v + triple w f v + triple w v f := by
  unfold pair linear triple
  simp only [mul_add,mul_left_comm (w _) a]
  have H : Integrable (fun t ↦ a*(w t*v t) + w t*corr f v t) :=
    ((hw.pair_int hv.integrable).const_mul a).add (hw.triple_int hf hv)
  rw [integral_add H (hw.triple_int hv hf),integral_add
    ((hw.pair_int hv.integrable).const_mul a) (hw.triple_int hf hv),integral_const_mul]
  rfl

theorem symm_int (hv : Piece b v) (hw : Piece s w) (hf : Piece r f) :
    Integrable (fun t ↦ v t * symm w f t) := by
  have P := hw.product_int hv hf (T := fun z ↦ z.2+z.1) (by fun_prop)
  have N := hw.product_int hv hf (T := fun z ↦ z.2-z.1) (by fun_prop)
  have h := (N.add P).integral_prod_right
  simp only [Pi.add_apply,← mul_add] at h
  unfold symm
  simp_rw [← integral_const_mul,mul_left_comm (v _) (w _)]
  exact h

theorem adj_int (hv : Piece b v) (hw : Piece s w) (hf : Piece r f) (a : ℝ) :
    Integrable (fun t ↦ v t * adj a f w t) := by
  unfold adj
  simp only [mul_add,mul_left_comm (v _) a]
  exact ((hv.pair_int hw.integrable).const_mul a).add (hv.symm_int hw hf)

theorem transpose (hw : Piece s w) (hf : Piece r f) (hv : Piece b v) (a : ℝ) :
    pair w (linear a f v) = pair v (adj a f w) := by
  rw [hw.pair_linear hf hv,pair_swap w v]
  have P := hw.product_int hv hf (T := fun z ↦ z.2+z.1) (by fun_prop)
  have N := hw.product_int hv hf (T := fun z ↦ z.2-z.1) (by fun_prop)
  have pm : pair v (symm w f) = triple w f v + triple w v f := by
    unfold triple pair symm corr
    have swap : Integrable (Function.uncurry (fun t x ↦
        w t * (v x * f (x-t)) + w t * (v x * f (x+t)))) (volume.prod volume) := N.add P
    simp_rw [← integral_const_mul, mul_left_comm (v _) (w _),mul_add]
    rw [← integral_integral_swap swap]
    have I (t : ℝ) : ∀ F : ℝ → ℝ, Measurable F →
        Integrable (fun x ↦ w t * (v x * f (F x))) := by
      intro F hF
      obtain ⟨K,_,hK⟩ := hf.bound
      exact (hv.integrable.mul_bdd (c := K) (hf.meas.comp hF).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hK _)).const_mul _
    have split (t : ℝ) :
        (∫ x, w t * (v x * f (x-t)) + w t * (v x * f (x+t))) =
        (∫ x, w t * (f x * v (x+t))) + ∫ x, w t * (v x * f (x+t)) := by
      rw [integral_add (I t _ (by fun_prop)) (I t _ (by fun_prop)),
        ← integral_add_right_eq_self (fun x ↦ w t * (v x * f (x-t))) t]
      simp only [add_sub_cancel_right,mul_comm (v _) (f _)]
    simp_rw [split,integral_const_mul]
    exact integral_add (hw.triple_int hf hv) (hw.triple_int hv hf)
  rw [add_assoc, ← pm]
  unfold pair adj
  simp only [mul_add,mul_left_comm (v _) a]
  rw [integral_add ((hv.pair_int hw.integrable).const_mul a) (hv.symm_int hw hf),integral_const_mul]

end Piece

theorem Adjoint.piece (d : Adjoint a s f w) : Piece s w :=
  ⟨d.meas,d.bdd,d.off⟩

theorem Adjoint.test (d : Adjoint a s f w) (hf : Piece s f) (hv : Piece s v) :
    pair w (linear a f v) = ∫ t, v t := by
  rw [d.piece.transpose hf hv]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  change v t * adj a f w t = v t
  by_cases ht : t ∈ Icc s 1
  · rw [show adj a f w t = 1 from d.eqn t ht,mul_one]
  · rw [hv.off t ht,zero_mul]

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Adjoint.test
#print axioms Ruler170.Stationary.Piece.mixed
