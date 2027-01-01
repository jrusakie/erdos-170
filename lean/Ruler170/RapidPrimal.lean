module

public import Ruler170.RapidEndpoint

/-! Uniform approximation by the rational primary curve at the chosen endpoint. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Rapid.Construct
open Stationary Exact Enclose

def primal (k : ℕ) : Item := Moving.pair (right k) system Short.seed k

theorem right_narrow (k : ℕ) : |(right k:ℝ)-b₀| ≤ Rate.halfWidth 0 := by
  obtain ⟨_,_,_,_,S⟩ := verified_residuals.narrow.toTables.arc.solve
  exact (right_bounds S k).2.2

theorem right_axis (k : ℕ) : (right k:ℝ) ∈ axis := narrow (right_narrow k)

theorem primal_residual (k : ℕ) :
    Approximation (primal k).x (right k) (primal k).f.val (0.0000001*(1/2:ℝ)^k) := by
  obtain ⟨U,F⟩ := Moving.pair_val (right_axis k) prepared k
  rw [primal,U,F]
  exact verified_residuals.narrow.residual (right_narrow k) k

/-- This includes the omitted strip and both endpoint values. -/
theorem primal_error {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (k : ℕ) :
    |((primal k).x:ℝ)-a| ≤ 0.00006*(1/2:ℝ)^k ∧
    ∀ x, |(primal k).f.val x - h x| ≤ 0.00006*(1/2:ℝ)^k := by
  let A := verified_residuals.narrow.toTables.arc
  obtain ⟨u,g,C,_⟩ := A.dual.base.existence (right_axis k)
  obtain ⟨l,r⟩ := (primal_residual k).near A.dual.base C
  obtain ⟨le,gap,_⟩ := right_bounds S k
  obtain ⟨ha,hb,H,_⟩ := A.slope.ordered S.1 C le
  have E : |u-a| ≤ 0.000002*(1/2:ℝ)^k := by
    rw [abs_sub_comm,abs_of_nonneg (by linarith only [ha,le] : 0 ≤ a-u)]
    exact hb.trans gap
  have pos : 0 < (1/2:ℝ)^k := by positivity
  constructor
  · rw [abs_sub_comm] at l
    exact (abs_sub_le _ u _).trans (by linarith only [l,E,pos])
  intro x
  have G := r x
  rw [abs_sub_comm] at G
  exact (abs_sub_le _ (g x) _).trans (by linarith only [G,H x,E,pos])

theorem dual_near (k : ℕ) :
    Nearby (right k) (adj (primal k).x (primal k).f.val)
      ((Mesh.grid (right_axis k)).model a₀ (Mesh.mat .dual Short.seed.val)) 0.0201 := by
  obtain ⟨a,b,h,w,S⟩ := verified_residuals.narrow.toTables.arc.solve
  have H := primal_error S k
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=k)
  have hs : |(right k:ℝ)-b₀| ≤ 0.0001 := by
    have t := right_narrow k
    norm_num [Rate.halfWidth] at t
    linarith only [t]
  have hu : |((primal k).x:ℝ) - a₀| ≤ 0.00036 :=
    (abs_sub_le _ a _).trans (by linarith only [H.1,S.atom_close,p])
  have hg (x : ℝ) : |(primal k).f.val x - Short.seed.val x| ≤ 0.00381 :=
    (abs_sub_le _ (h x) _).trans (by linarith only [H.2 x,S.primal_close x,p])
  have T := verified_residuals.narrow.mesh
  exact Mesh.nearby (T.all .dual) (by norm_num) T.height (right_axis k) hs
    (primal_residual k).piece hu hg (by norm_num)

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.primal_error
#print axioms Ruler170.Rapid.Construct.dual_near
