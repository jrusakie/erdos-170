module

public import Ruler170.Stationary

/-!
# Error from an arbitrary trial point in the box

The same inverse bounds are used at every accuracy. Neither the location
of a true solution nor a second inversion enters the definition of a point.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

/-- Only primal data at an arbitrary prescribed boundary. -/
structure Approximation (u s : ℝ) (g : ℝ → ℝ) (e : ℝ) : Prop where
  loc : s ∈ axis
  atom : |u-0.6266| ≤ 0.001
  piece : Piece s g
  close : ∀ t ∈ Icc (0:ℝ) 1, |g t - model t| ≤ 0.001
  edge : |g s| ≤ e
  residual : ∀ t ∈ Icc s 1, |u*g t+phi g t-1| ≤ e

/-- Two further residuals of the candidate dual. -/
structure DualPoint (u s : ℝ) (g q : ℝ → ℝ) (e : ℝ) : Prop extends Approximation u s g e where
  dual : Piece s q
  bd : ∀ t, |q t| ≤ 1.4
  transpose : ∀ t ∈ Icc s 1, |adj u g q t-1| ≤ e
  moment : |defect g q| ≤ e

variable {a b s r u e : ℝ} {w h p v f g q G : ℝ → ℝ}

theorem Approximation.error_nonneg (T : Approximation u s g e) : 0 ≤ e :=
  (abs_nonneg _).trans T.edge

theorem Approximation.box (T : Approximation u s g e) (J : Trial a₀ s G) :
    Box s 0.018 (u-a₀) (g-G) := by
  refine ⟨T.piece.sub J.bound.base,?_,?_⟩
  · have H := abs_sub_le u 0.6266 a₀
    rw [abs_sub_comm 0.6266] at H
    linarith only [H,T.atom,J.atom]
  · intro t
    rw [Pi.sub_apply]
    by_cases ht : t ∈ Icc s 1
    · have h₀ : t ∈ Icc (0:ℝ) 1 := ⟨(axis_pos T.loc).le.trans ht.1,ht.2⟩
      have H := abs_sub_le (g t) (model t) (G t)
      rw [abs_sub_comm (model t) (G t)] at H
      linarith only [H,T.close t h₀,J.poly t h₀]
    · rw [T.piece.off t ht,J.bound.base.off t ht]
      norm_num

theorem expansion_at (J : Piece s G) (hg : Piece s g) (u t : ℝ) :
    u*g t + phi g t - 1 = a₀*G t + phi G t - 1 +
      joint a₀ G (u-a₀) (g-G) t + quadratic (u-a₀) (g-G) t := by
  have E := J.expansion (hg.sub J) t
  rw [add_sub_cancel] at E
  unfold joint linear quadratic
  rw [E,Pi.sub_apply]
  ring

/-- Residual-to-solution conversion uniform in both the boundary and the accuracy. -/
theorem Approximation.near (T : Approximation u s g e) (data : Family h) (A : Candidate a s f) :
    |a-u| ≤ 300*e ∧ ∀ t, |f t - g t| ≤ 300*e := by
  obtain ⟨g₀,J,_⟩ := data.clip _ T.loc
  have hf := (J.to_fixed A).1
  have hg := T.box J
  let S := Set.range (fun t ↦ |f t - g t|)
  let D := max |a-u| (sSup S)
  have bd : BddAbove S := by
    obtain ⟨K,hK⟩ := (A.piece.sub T.piece).bdd
    exact ⟨K,by rintro _ ⟨t,rfl⟩; exact hK t⟩
  have hx : |a-u| ≤ D := le_max_left _ _
  have hv (t) : |f t - g t| ≤ D := (le_csSup bd ⟨t,rfl⟩).trans (le_max_right _ _)
  have hd := (abs_nonneg _).trans hx
  have he := T.error_nonneg
  have H (t : ℝ) (ht : t ∈ Icc s 1) :
      |joint a₀ g₀ (a-u) (f-g) t| ≤ e + 3.36*0.018*D := by
    have X : |(a-a₀) - (u-a₀)| ≤ D := by rw [sub_sub_sub_cancel_right]; exact hx
    have V (y) : |(f-g₀) y - (g-g₀) y| ≤ D := by
      simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
      exact hv _
    have L := quad_diff hf hg T.loc ht.1 X V
    have K := joint_sub (a := a₀) J.bound.base hf.piece hg.piece (a-a₀) (u-a₀) t
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at K
    have Q := expansion_at J.bound.base A.piece a t
    have R := expansion_at J.bound.base T.piece u t
    rw [abs_le]
    constructor <;> linarith only [K,Q,R,A.eqn t ht,abs_le.mp L,abs_le.mp (T.residual t ht)]
  obtain ⟨ls,lv⟩ := J.bound.control (A.piece.sub T.piece) (by positivity) H
  rw [Pi.sub_apply,A.boundary,zero_sub,abs_neg] at ls
  let M := 16.7*e + 0.942*D
  have L : |a-u| ≤ M := by
    unfold M
    linarith only [ls,T.edge,he,hd]
  have V (t : ℝ) : |f t - g t| ≤ M := by
    unfold M
    have l := lv t
    rw [Pi.sub_apply] at l
    linarith only [ls,T.edge,he,hd,l]
  have cut : D ≤ M := max_le L (csSup_le (range_nonempty _)
    (by rintro _ ⟨t,rfl⟩; exact V t))
  unfold M at cut
  have H' : D ≤ 300*e := by linarith only [cut,he]
  exact ⟨hx.trans H',fun t ↦ (hv t).trans H'⟩

theorem Approximation.mass_error (T : Approximation u s g e) (data : Family h)
    (A : Candidate a s f) : |mass a f - mass u g| ≤ 552*e := by
  obtain ⟨lx,lf⟩ := T.near data A
  have he := T.error_nonneg
  have E := (A.piece.sub T.piece).integral_le A.start (by positivity) lf
  rw [integral_sub' A.integrable T.piece.integrable] at E
  unfold mass
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add lx E).trans_eq (by ring))

theorem DualPoint.near (T : DualPoint u s g q e) (data : Multipliers h v)
    (A : Candidate a s f) (d : Adjoint a s f w) :
    (∀ t, |w t - q t| ≤ 5700*e) ∧ |defect f w| ≤ 9000*e := by
  obtain ⟨la,lf⟩ := T.toApproximation.near data.base A
  have he := T.error_nonneg
  have sizeQ := T.dual.size_le A.start (by norm_num) T.bd
  have H := (data.inv A).norm _ (d.piece.sub T.dual) (1130*e) (by positivity) (by
    intro x hx
    rw [adj_sub A.piece d.piece T.dual,show adj a f w x = 1 from d.eqn _ hx,abs_sub_comm]
    have L := adj_change A.piece T.piece T.dual la lf T.bd x
    linarith only [abs_sub_le (adj a f q x) (adj u g q x) 1,L,
      mul_le_mul_of_nonneg_right sizeQ he,T.transpose x hx,he])
  have close (t : ℝ) : |w t - q t| ≤ 5700*e := by
    refine (H t).trans ?_
    linarith only [he]
  refine ⟨close,?_⟩
  have I := pair_right (w := w-q) A.integrable close
  rw [pair_swap, pair_sub (A.piece.pair_int d.piece.integrable) (A.piece.pair_int T.dual.integrable),
    pair_swap f w, pair_swap f q] at I
  have J := pair_left (f := f-g) T.dual.integrable lf
  rw [pair_sub (T.dual.pair_int A.integrable) (T.dual.pair_int T.piece.integrable)] at J
  have F := A.piece.size_le A.start (by norm_num) A.height
  have G : |1-pair q g| ≤ e := T.moment
  change |1-pair w f| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp G,abs_le.mp I,abs_le.mp J,he,
    mul_le_mul_of_nonneg_right F he,mul_le_mul_of_nonneg_right sizeQ he]

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Approximation.near
#print axioms Ruler170.Stationary.DualPoint.near
