module

public import Ruler170.ClusterSplit
public import Ruler170.VertexTest

/-!
# Four vertex tests instead of a lower bound for the quadratic term

Both equalities in the spectral input are on actual measures. The
density and the difference law are those of the given competitor.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual Identity Identity.Terms Reduction Spectral

namespace Smoothed
variable {s : Setting} (u : Smoothed s)

def fixedForm :=
  let t := u.terms
  (-t.N t.d t.d/2) + s.v^2/(2*s.m) + t.L (t.c t.d t.h)

def slopeForm :=
  let t := u.terms
  t.L (t.c t.d t.p) + t.Y (t.c t.d t.d)

def frontForm := u.terms.L (u.terms.k u.terms.d)
def densityForm := u.terms.L (u.terms.c u.terms.u u.terms.d)

theorem split_form : u.quadratic = u.fixedForm + s.β*u.slopeForm +
    s.A*u.frontForm + u.densityForm := by
  have E : u.terms.β = s.β := rfl
  simp only [quadratic,Q,RD,Terms.H,fixedForm,slopeForm,frontForm,densityForm,
    u.atom,E,map_add,map_smul,smul_eq_mul]
  ring

def leakage (v : ℝ) : ℝ := if v = 0 then 0 else (Cluster.row v).h v

structure Frequencies (q x y : ℝ) (σ : Measure ℝ) : Prop where
  mass : σ.real univ = q
  front : u.frontForm = shifted s.μ σ
  density : u.densityForm = actual s.μ s.b σ
  pair_bound : Spectral.charge s.b σ ≤ radius*q
  tail : s.A * loss s.V σ ≤ leakage s.V
  four : Vertices u.fixedForm u.slopeForm (level σ) (pair s.b σ-radius*q) (0.041*q+x+0.25*y)

theorem quadratic_bound (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    {q x y : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ] (H : u.Frequencies q x y σ) :
    0.041*q+x+0.25*y - floorLoss s.V*q - leakage s.V ≤ u.quadratic := by
  have p := abs_le.mp (s.shift_cap d l)
  have E := apply_vertices H.mass H.pair_bound (d.var_le.trans (by norm_num)) (s.lo d) d.high
    (s.low_beta d) (show s.β ≤ 0.0071 by linarith only [p.2]) H.tail H.four
  rw [u.split_form,H.front,H.density]
  exact E

def Direct (q : ℝ) : Prop :=
  if s.V = 0 then
    2.22255*s.β^2 ≤ u.core ∧ u.terms.ell = 0 ∧ |u.force| ≤ 22.747*√q
  else
    let p := Cluster.row s.V
    p.m s.V*s.V - 59*|s.β| *s.V + 2.21*s.β^2 - 3.7*|s.β| *√s.V*√q ≤ u.core ∧
    |u.terms.ell| ≤ √(0.063032*p.j s.V)*√s.V*√q ∧ |u.force| ≤ 24.5*√q

def Costs (q x y : ℝ) : Prop :=
  (∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ u.Frequencies q x y σ) ∧ u.Direct q

theorem parts_of_costs (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    {q x y : ℝ} (H : u.Costs q x y) : u.Parts q x y := by
  obtain ⟨⟨σ,i,T⟩,C⟩ := H
  unfold Direct at C
  have E := u.quadratic_bound d l T
  unfold Parts Cluster.Inputs
  unfold leakage floorLoss at E
  by_cases e : s.V = 0
  · rw [ite_eq_left e] at C ⊢
    rw [ite_eq_left e,ite_eq_left e] at E
    exact ⟨C.1,C.2.1,C.2.2,by linarith only [E]⟩
  rw [ite_eq_right e] at C ⊢
  rw [ite_eq_right e,ite_eq_right e] at E
  exact ⟨C.1,C.2.1,C.2.2,by linarith only [E]⟩

end Smoothed
end Ruler170.Borel
#print axioms Ruler170.Borel.Smoothed.quadratic_bound
