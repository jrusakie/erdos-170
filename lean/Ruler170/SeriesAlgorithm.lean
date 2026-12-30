module

public import Ruler170.Truncated

/-!
# An approximation at every order, without an assumed evaluator

The only inputs for the error statement are the fixed polynomial tests.
The output is defined using finite sums, integrals, matrix arithmetic and
real comparisons. The rational implementation and its cost are explained
in the paper. These definitions are specifications, not compiled programs.
-/

@[expose] public section
open MeasureTheory Set Finset
open scoped Classical
noncomputable section

namespace Ruler170.Stationary.Series

variable {s : ℝ} {h p v : ℝ → ℝ}

def approximatePair (hs : s ∈ axis) (h : ℝ → ℝ) (k : ℕ) : Pair :=
  let u := part (terms hs h) (k+8)
  (a₀+u.1,padded s h 0 + u.2)

def massAt (h : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hs : s ∈ axis then
    let x := approximatePair hs h k
    mass x.1 x.2
  else 0

def algorithm (h : ℝ → ℝ) (n : ℕ) := output (massAt h) n

namespace Narrow
variable (T : Narrow h v p)
include T

theorem residual (hs : |s-b₀| ≤ Rate.halfWidth 0) (k : ℕ) :
    let x := approximatePair (narrow hs) h k
    Approximation x.1 s x.2 (0.0000001*(1/2:ℝ)^k) := by
  let X := terms (narrow hs) h
  let n := k+8
  let u := part X n
  let g := padded s h 0
  have hn : 0 < n := by omega
  have bu := part_box (T.bounds hs) n
  have hg := Pad.piece T.primal s 0
  refine ⟨narrow hs,?_,hg.add bu.piece,?_,?_,?_⟩
  · have H : |u.1| ≤ 0.0005 := bu.scalar
    change |a₀ + u.1 - 0.6266| ≤ _
    have G : |a₀-0.6266| ≤ 0.000001 := by norm_num [a₀]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp G,abs_le.mp H]
  · intro t ht
    have H : |u.2 t| ≤ 0.0005 := bu.func _
    change |g t + u.2 t - model t| ≤ _
    have K : |g t - h t| ≤ 0.000004 := T.clip hs t
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp H,abs_le.mp K,abs_le.mp (T.poly t ht)]
  · change |(g+u.2) s| ≤ _
    rw [T.node_zero hs hn,abs_zero]
    positivity
  intro t ht
  change |(a₀+u.1)*(g+u.2) t + phi (g+u.2) t - 1| ≤ _
  rw [T.remainder hs hn t ht]
  apply (abs_add_le _ _).trans
  apply le_trans _ ((tail n).trans (target k))
  have b := T.bounds hs n
  exact add_le_add (T.close hs _ b.piece _ (positive n) b.func _ ht)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
      prod_bound (narrow hs) (T.bounds hs i.1) (T.bounds hs i.2) ht))

theorem evaluator : Evaluator (massAt h) := by
  intro s hs k
  refine ⟨_,_,T.residual hs k,?_⟩
  simp [massAt,narrow hs]

theorem accuracy (n : ℕ) : |algorithm h n - number| < (1/2:ℝ)^n :=
  T.toTables.arc.approximate T.evaluator n

end Narrow
end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.Narrow.evaluator
#print axioms Ruler170.Stationary.Series.Narrow.accuracy
