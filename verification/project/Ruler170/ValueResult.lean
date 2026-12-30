module

public import Ruler170.ValueAssembly

/-! El valor de la sucesión oficial con un solo pago afín y una fuga libre. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open SparseRulers Reduction

/-- La fuga también se elige antes de todo frente de la misma varianza. -/
def ValueFamilies (A : Axes) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k) (price : ℝ),
    p.Even ∧ LossCap p v price ∧
    ∀ u, Domain (exactSource A exactPair.2) u → Extended u → u.V = v →
      Windows u p A ∧ Bill u p price

theorem ValueFamilies.local_mass {A : Axes} (f : ValueFamilies A)
    (g : (referencePlan A chosenTable).LowGeometry) (s : Setting) (hf : Feasible s.μ)
    (d : Localization.Core s.a s.b s.μ) (hv : 0 < s.V) :
    s.m ≤ s.μ.real (Icc 0 1) := by
  obtain ⟨k,p,c,even,hc,h⟩ := f s.V ⟨hv,d.var_le⟩
  have M := chosen_model A s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  have D : Domain (exactSource A exactPair.2) (front s w) :=
    domain_of_corners_core s w rfl rfl d
  obtain ⟨W,B⟩ := h _ D (extended D) rfl
  exact assembled g s w A hf d M.order M.residual M.fit even hc W B

theorem ValueFamilies.at_reached {A : Axes} (f : ValueFamilies A)
    (g : (referencePlan A chosenTable).LowGeometry)
    {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ) (r : Localization.Reached μ)
    (x : 0 < μ {0.01}) : a + (∫ t, h t) ≤ μ.real (Icc 0 1) := by
  obtain ⟨q,e,z⟩ := r
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨p,V⟩ := (T.variation S.1).exists
  have d := z.core e hf al au bl bu
  have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
  let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,h,w,p,S,V⟩
  exact f.local_mass g s hf d (variance_pos_of_atom hf hi x)

end Ruler170.Affine

namespace Erdos170
open Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Reduction Ruler170.Branches.Trees.RootArc
open Ruler170.Wirtinger.Trace.IntegerAxes

theorem erdos170.bill_lower {A : Axes} (l : Localization.AfterLeft)
    (g : (referencePlan A chosenTable).LowGeometry) (f : Affine.ValueFamilies A) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) := by
  have T := Enclose.verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S,H⟩ := T.select.1
  have upper := T.arc.enclosure.2.1
  rw [H] at upper
  rw [Enclose.verified_residuals.answer_eq,H]
  apply lower_of_atoms
  intro μ fin hf left right
  by_cases cut : (μ.real (Icc 0 1))^2 ≤ 2.43677664
  · rcases nine_oriented nine l μ fin hf cut with c|c
    · exact f.at_reached g S hf c left
    exact (f.at_reached g S (reflect_feasible hf) c (reflect_atom right)).trans_eq (mass_reflect μ)
  exact (Assembly.above_cutoff (mass_pos S.1.profile) upper measureReal_nonneg
    (lt_of_not_ge cut)).le

variable (l : Localization.AfterLeft) {J : (plan chosenTable).JetData} (h : J.Bounds)
    (tests : ∀ r ∈ Second, UpperTest ((plan chosenTable).sign 0.6219 r))
    (f : Affine.ValueFamilies chosen)
include l h tests f

theorem erdos170.flexible_lower :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) :=
  erdos170.bill_lower l (IntegerAxes.geometry h tests) f

theorem erdos170.flexible_value :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ j : ℕ, |(Short.value j : ℝ) - erdos170.answer| < (1/2:ℝ)^j :=
  erdos170.value_from_lower (erdos170.flexible_lower l h tests f)

end Erdos170
open Ruler170.Affine Erdos170
#print ValueFamilies
#check @ValueFamilies.local_mass
#check @erdos170.bill_lower
#check @erdos170.flexible_lower
#check @erdos170.flexible_value
#print axioms ValueFamilies.at_reached
#print axioms erdos170.flexible_lower
#print axioms erdos170.flexible_value
