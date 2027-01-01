module

public import Ruler170.Terms

/-!
# The residual is exactly the discarded part of the product
-/

@[expose] public section
open MeasureTheory Set Finset
noncomputable section

namespace Ruler170.Stationary.Series

variable {s : ℝ} {g : ℝ → ℝ}

def part (X : ℕ → Pair) (n : ℕ) : Pair :=
  (∑ i ∈ range (n+1), (X i).1,fun t ↦ ∑ i ∈ range (n+1), (X i).2 t)

theorem part_box {X : ℕ → Pair} (b : ∀ i, InBox s (X i) (radius i)) (n : ℕ) :
    InBox s (part X n) 0.0005 := by
  have B (t : ℝ) : |(part X n).2 t| ≤ 0.0005 := by
    simp only [part]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (unweighted n))
    exact sum_le_sum fun i _ ↦ (b i).func t
  refine ⟨⟨?_,⟨_,B⟩,?_⟩,?_,B⟩
  · simp only [part]
    exact Finset.measurable_fun_sum _ (fun i _ ↦ (b i).piece.meas)
  · intro t ht
    simp only [part]
    exact sum_eq_zero fun i _ ↦ (b i).piece.off _ ht
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i _ ↦ (b i).scalar)).trans (unweighted n))

theorem corr_R {X : ℕ → Pair} (hg : Piece s g)
    (b : ∀ i, InBox s (X i) (radius i)) (n : ℕ) (t : ℝ) :
    corr g (part X n).2 t = ∑ i ∈ range (n+1), corr g (X i).2 t := by
  simp only [corr,part,mul_sum]
  exact integral_finsetSum _ (fun i _ ↦ hg.product (b i).piece.integrable t)

theorem corr_L {X : ℕ → Pair} (hg : Piece s g)
    (b : ∀ i, InBox s (X i) (radius i)) (n : ℕ) (t : ℝ) :
    corr (part X n).2 g t = ∑ i ∈ range (n+1), corr (X i).2 g t := by
  simp only [corr,part,sum_mul]
  exact integral_finsetSum _ (fun i _ ↦ (b i).piece.product hg.integrable t)

theorem linear_total {X : ℕ → Pair} (hg : Piece s g)
    (b : ∀ i, InBox s (X i) (radius i)) (n : ℕ) (t : ℝ) :
    joint a₀ g (part X n).1 (part X n).2 t =
    ∑ i ∈ range (n+1), joint a₀ g (X i).1 (X i).2 t := by
  simp only [joint,linear,sum_add_distrib,corr_R hg b,corr_L hg b]
  simp only [part,mul_sum,sum_mul]

theorem quadratic_total {X : ℕ → Pair} (b : ∀ i, InBox s (X i) (radius i))
    (n : ℕ) (t : ℝ) :
    quadratic (part X n).1 (part X n).2 t =
    ∑ i ∈ square n, product (X i.1) (X i.2) t := by
  change _ * _ + corr (part X n).2 (part X n).2 t = _
  rw [square, sum_product,corr_L (part_box b n).piece b]
  simp_rw [product,sum_add_distrib,corr_R (b _).piece b]
  simp only [part,sum_mul,mul_sum]
  exact congrArg (· + _) sum_comm

theorem telescope (n : ℕ) (hn : 0 < n) (L E : ℕ → ℝ) (B : ℕ × ℕ → ℝ)
    (r : ℝ) (init : L 0 = 0) (zero : E 0 = 0)
    (step : ∀ k, L (k+1) = E (k+1) - ((if k = 0 then r else 0) + E k +
      ∑ i ∈ diagonal k, B i)) :
    r + (∑ k ∈ range (n+1), L k) + ∑ p ∈ square n, B p =
    E n + ∑ p ∈ high n, B p := by
  have e : (∑ k ∈ range n, if k = 0 then r else 0) = r := by simp [hn]
  have z : (∑ k ∈ range n, E (k+1)) = (∑ k ∈ range n, E k) + E n := by
    have H := sum_range_succ' E n
    rw [zero,add_zero,sum_range_succ] at H
    exact H.symm
  rw [sum_range_succ' L,init,add_zero]
  simp_rw [step]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,e,z,← rest]
  ring

namespace Narrow
variable {h v p : ℝ → ℝ} (T : Narrow h v p)
include T

theorem node_zero (hs : |s-b₀| ≤ Rate.halfWidth 0) {n : ℕ} (hn : 0 < n) :
    let X := terms (narrow hs) h
    (padded s h 0 + (part X n).2) s = 0 := by
  let X := terms (narrow hs) h
  have E (i : ℕ) : (X (i+1)).2 s = if i = 0 then -padded s h 0 s else 0 :=
    (T.equations hs i).1
  change padded s h 0 s + (∑ i ∈ range (n+1), (X i).2 s) = 0
  rw [sum_range_succ' (fun i ↦ (X i).2 s)]
  simp_rw [E]
  simp [X,hn,term_zero]

theorem remainder (hs : |s-b₀| ≤ Rate.halfWidth 0) {n : ℕ} (hn : 0 < n)
    (t : ℝ) (ht : t ∈ Icc s 1) :
    let X := terms (narrow hs) h
    let u := part X n
    let g := padded s h 0
    (a₀+u.1)*(g + u.2) t + phi (g+u.2) t - 1 =
      error (narrow hs) h (X n) t +
      ∑ i ∈ high n, product (X i.1) (X i.2) t := by
  let X := terms (narrow hs) h
  let g := padded s h 0
  let L := fun i ↦ joint a₀ g (X i).1 (X i).2 t
  let E := fun i ↦ error (narrow hs) h (X i) t
  let B := fun i : ℕ × ℕ ↦ product (X i.1) (X i.2) t
  have hg := Pad.piece T.primal s 0
  have init : L 0 = 0 := by simp [L,X,term_zero,joint,linear,corr]
  have e0 : E 0 = 0 := by
    have b := T.bounds hs 0
    have Q : |E 0| ≤ 0.013*radius 0 := T.close hs _ b.piece _ (positive 0) b.func _ ht
    rw [start,mul_zero] at Q
    exact abs_nonpos_iff.mp Q
  have step (k : ℕ) : L (k+1) = E (k+1) -
      ((if k = 0 then R s h t else 0) + E k + ∑ i ∈ diagonal k, B i) := by
    have C := (T.equations hs k).2 t ht
    change D (narrow hs) h (X (k+1)) t =
      -((if k = 0 then R s h t else 0) + E k + ∑ i ∈ diagonal k, B i) at C
    rw [sub_eq_add_neg,← C]
    unfold L E D error joint g
    ring
  have S := telescope n hn L E B (R s h t) init e0 step
  have A := expansion_at hg (hg.add (part_box (T.bounds hs) n).piece) (a₀+(part X n).1) t
  rw [add_sub_cancel_left,add_sub_cancel_left,linear_total hg (T.bounds hs),
    quadratic_total (T.bounds hs)] at A
  exact A.trans S

end Narrow
end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.Narrow.remainder
