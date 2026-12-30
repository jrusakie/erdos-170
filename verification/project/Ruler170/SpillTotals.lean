module

public import Ruler170.SpillBracket

/-! Propagación simultánea de las cotas de los dos momentos. Control de todo punto intermedio. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

def Boxed (f : Test) (a b c : ℝ) := ∀ z ∈ Icc a b, |f.val z| ≤ c

structure Totals (f : Test) (x p m : ℝ) : Prop where
  up : 4*flux f 4 x ≤ p
  down : 4*flux f (-4) x ≤ m

def Crest (f : Test) (a b k : ℝ) :=
  ∀ x ∈ Icc a b, 4*flux f 4 x + 0.32 ≤ k * exp (4*x)

theorem Totals.start (f : Test) : Totals f 0 0 0 := by
  constructor <;> simp [flux_zero]

variable {f : Test} {a b c p m l h r s L H R S : ℝ}

theorem Totals.step (P : Totals f a p m) (X : Bracket a l h r s) (Y : Bracket b L H R S)
    (C : Boxed f a b c) (e : a ≤ b) {u v : ℝ}
    (j : p + c^2*(H-l) ≤ u) (k : m + c^2*(s-R) ≤ v) : Totals f b u v := by
  constructor
  · have E := flux_inc (k := 4) (by norm_num) e C
    linarith only [P.up,j,E,mul_le_mul_of_nonneg_left X.up.1 (sq_nonneg c),
      mul_le_mul_of_nonneg_left Y.up.2 (sq_nonneg c)]
  have E := flux_inc (k := -4) (by norm_num) e C
  linarith only [P.down,k,E,mul_le_mul_of_nonneg_left X.down.2 (sq_nonneg c),
    mul_le_mul_of_nonneg_left Y.down.1 (sq_nonneg c)]

theorem Totals.crest (P : Totals f a p m) (X : Bracket a l h r s) (Y : Bracket b L H R S)
    (C : Boxed f a b c) {k : ℝ} (j : p+0.32 ≤ k*l)
    (v : p+0.32+c^2*(H-l) ≤ k*H) : Crest f a b k := by
  intro x hx
  have E := flux_inc (k := 4) (by norm_num) hx.1 (fun z hz ↦ C z ⟨hz.1,hz.2.trans hx.2⟩)
  have D := mul_le_mul_of_nonneg_left X.up.1 (sq_nonneg c)
  rcases le_total (c^2) k with t | t
  · have U : l ≤ exp (4*x) :=
      X.up.1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 (by norm_num)))
    linarith only [P.up,E,j,D,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr U)]
  have U : exp (4*x) ≤ H :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by norm_num))).trans Y.up.2
  linarith only [P.up,E,v,D,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr U)]

theorem Crest.join {k : ℝ} (i : Crest f a b k) (j : Crest f b c k) : Crest f a c k := by
  intro x h
  rcases le_total x b with e | e
  · exact i x ⟨h.1,e⟩
  exact j x ⟨e,h.2⟩

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.Totals.step
#check @Wide.Totals.crest
#check @Wide.Crest.join
#print axioms Wide.Totals.step
#print axioms Wide.Totals.crest
#print axioms Wide.Crest.join
