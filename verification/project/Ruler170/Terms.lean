module

public import Ruler170.Border
public import Ruler170.Weights

/-!
# Finite orders of the rational recurrence

Order zero is identically zero. Each step uses the matrix inverse and the
previous orders only. In particular neither the true branch nor a ball
enclosure of that branch is used in the formula.
-/

@[expose] public section
open MeasureTheory Set Finset
noncomputable section

namespace Ruler170.Stationary.Series

variable {s : ℝ} {h v p : ℝ → ℝ}

def R (s : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  let g := padded s h 0
  a₀*g t + phi g t - 1

def error (hs : s ∈ axis) (h : ℝ → ℝ) (X : Pair) (t : ℝ) :=
  linear a₀ (padded s h 0) X.2 t - (Mesh.grid hs).model a₀ (Mesh.mat .primal h) X.2 t

def product (X Y : Pair) (t : ℝ) := X.1 * Y.2 t + corr X.2 Y.2 t

def rhs (hs : s ∈ axis) (h : ℝ → ℝ) (n : ℕ) (X : ℕ → Pair) : Pair :=
  (if n = 0 then -padded s h 0 s else 0,
    fun t ↦ -((if n = 0 then R s h t else 0) + error hs h (X n) t +
      ∑ i ∈ diagonal n, product (X i.1) (X i.2) t))

def terms (hs : s ∈ axis) (h : ℝ → ℝ) : ℕ → Pair :=
  grow fun n X ↦ solve hs h (rhs hs h n X)

theorem term_zero (hs : s ∈ axis) (h : ℝ → ℝ) : terms hs h 0 = 0 := by
  unfold terms
  rw [grow]

theorem term_succ (hs : s ∈ axis) (h : ℝ → ℝ) (n : ℕ) :
    terms hs h (n+1) = solve hs h (rhs hs h n (terms hs h)) := by
  apply grow_step
  intro X Y eq
  have E (t : ℝ) :
      (∑ i ∈ diagonal n, product (X i.1) (X i.2) t) =
       ∑ i ∈ diagonal n, product (Y i.1) (Y i.2) t :=
    sum_congr rfl fun i hi ↦ by rw [eq i.1 (index hi).1,eq i.2 (index hi).2.1]
  unfold rhs
  simp_rw [eq n le_rfl,E]

theorem prod_bound {X Y : Pair} {r u : ℝ} (hs : s ∈ axis) (hx : InBox s X r)
    (hy : InBox s Y u) {t : ℝ} (ht : t ∈ Icc s 1) : |product X Y t| ≤ 2*r*u := by
  have hr := (abs_nonneg _).trans hx.scalar
  have hu := (abs_nonneg _).trans hy.scalar
  have H := hx.piece.corr_le hy.piece hs ht.1 hx.func hy.func
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have b := mul_le_mul hx.scalar (hy.func t) (abs_nonneg _) hr
  linarith only [H,b,mul_nonneg hr hu]

theorem prod_meas {X Y : Pair} (hx : Piece s X.2) (hy : Piece s Y.2) :
    Measurable (product X Y) :=
  (measurable_const.mul hy.meas).add (hx.continuous_corr hy.integrable).measurable

namespace Narrow

variable (T : Narrow h v p)
include T

theorem initial (hs : |s-b₀| ≤ Rate.halfWidth 0) :
    |padded s h 0 s| ≤ 0.000004 ∧ ∀ t ∈ Icc s 1, |R s h t| ≤ 0.000004 := by
  have u := narrow hs
  have l := (axis_bounds u).2
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  norm_num [Rate.halfWidth] at hl hu
  constructor
  · rw [Pad.zero_on T.primal ⟨le_rfl,show s ≤ 1 by linarith⟩]
    rcases lt_or_ge s b₀ with a|a
    · rw [T.primal.off s (fun e ↦ not_lt.mpr e.1 a),abs_zero]
      norm_num
    · exact T.tip _ ⟨a,by linarith⟩
  intro t ht
  by_cases a : b₀ ≤ t
  · let g := padded s h 0
    have H := T.first t ⟨a,ht.2⟩
    have hp := axis_left centre_mem T.primal
    have hg := axis_left u (Pad.piece T.primal s 0)
    have area := (T.toTables.clipped u).2
    have bh : ∀ x, |g x| ≤ 1.6 := Pad.height T.mesh.height (by norm_num)
    have e := (Pad.mixed hg hp hg bh t).1
    have f := (Pad.mixed hg hp hp T.mesh.height t).2
    unfold R
    dsimp only
    rw [Pad.zero_on T.primal ht]
    change |a₀*h t + corr g g t - 1| ≤ _
    change |a₀*h t + corr h h t - 1| ≤ _ at H
    apply abs_le.mpr
    constructor
    · linarith only [area,(abs_le.mp e).1,(abs_le.mp f).1,(abs_le.mp H).1]
    · linarith only [area,(abs_le.mp e).2,(abs_le.mp f).2,(abs_le.mp H).2]
  · have st := ht.1
    have low : s ≤ b₀ := st.trans (le_of_not_ge a)
    have eq : padded s h 0 = h := by
      funext y
      by_cases hy : y ∈ Icc s 1
      · exact Pad.zero_on T.primal hy
      · rw [(Pad.piece T.primal s 0).off _ hy,(T.primal.extend low).off _ hy]
    simp only [R,eq,T.primal.off t (fun w ↦ a w.1),mul_zero,zero_add]
    exact (T.before _ ⟨by linarith,lt_of_not_ge a⟩).trans (by norm_num)

theorem forcing (hs : |s-b₀| ≤ Rate.halfWidth 0) {X : ℕ → Pair} {n : ℕ}
    (b : ∀ i ≤ n, InBox s (X i) (radius i)) :
    Input s (rhs (narrow hs) h n X) (rhsSize n radius) := by
  have u := narrow hs
  have G := Pad.piece T.primal s 0
  have I := T.initial hs
  have bd := b n le_rfl
  have hn := positive n
  have sumpos : 0 ≤ ∑ i ∈ diagonal n, 2 * radius i.1 * radius i.2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (by norm_num) (positive _)) (positive _)
  constructor
  · have e : Measurable (error u h (X n)) :=
      ((Mesh.regular .primal G).meas _ bd.piece).sub
        (((Mesh.grid u).regular _).meas _ bd.piece)
    have r : Measurable (R s h) := (measurable_const.mul G.meas).add
      G.continuous_phi.measurable |>.sub measurable_const
    have m : Measurable (fun t ↦ if n = 0 then R s h t else 0) := by
      by_cases E : n = 0
      · simpa only [E,↓reduceIte] using r
      · simpa only [E,↓reduceIte] using (measurable_const : Measurable (fun _ : ℝ ↦ (0:ℝ)))
    exact ((m.add e).add (Finset.measurable_fun_sum _ fun i hi ↦
      prod_meas (b i.1 (index hi).1).piece (b i.2 (index hi).2.1).piece)).neg
  · simp only [rhs,rhsSize]
    split
    · rw [abs_neg]
      linarith only [I.1,hn,sumpos]
    · rw [abs_zero]
      positivity
  · intro t ht
    have x : |if n = 0 then R s h t else 0| ≤ (if n = 0 then 0.000004 else 0:ℝ) := by
      split
      · exact I.2 _ ht
      · simp
    have y : |error u h (X n) t| ≤ 0.013*radius n := T.close hs _ bd.piece _ hn bd.func t ht
    simp only [rhs,abs_neg,rhsSize]
    apply (abs_add_le _ _).trans
    apply add_le_add ((abs_add_le _ _).trans (add_le_add x y))
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i hi ↦ prod_bound u (b _ (index hi).1) (b _ (index hi).2.1) ht

theorem bounds (hs : |s-b₀| ≤ Rate.halfWidth 0) (n : ℕ) :
    InBox s (terms (narrow hs) h n) (radius n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [term_zero,start]
      exact ⟨Piece.zero s,by simp,fun _ ↦ by simp⟩
    | succ k =>
      rw [term_succ,recurrence]
      exact (T.solve_spec hs (T.forcing hs (fun i hi ↦ ih i (by omega)))).1

theorem equations (hs : |s-b₀| ≤ Rate.halfWidth 0) (n : ℕ) :
    let X := terms (narrow hs) h
    (X (n+1)).2 s = (rhs (narrow hs) h n X).1 ∧
    ∀ t ∈ Icc s 1, D (narrow hs) h (X (n+1)) t = (rhs (narrow hs) h n X).2 t := by
  dsimp only
  rw [term_succ]
  exact (T.solve_spec hs (T.forcing hs (fun i _ ↦ T.bounds hs i))).2

end Narrow
end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.Narrow.bounds
#print axioms Ruler170.Stationary.Series.Narrow.equations
