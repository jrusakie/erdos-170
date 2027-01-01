module

public import Ruler170.EncloseCorner

/-!
# Smooth pieces of the two corrected functions
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

theorem G_reg : Regular G S := by
  constructor
  · unfold G ramp
    fun_prop
  intro x a b _
  have p := ramp_D a
  have q := ramp_D b
  have r := (p.const_mul 3.07).add (((p.pow 2).sub (q.pow 2)).const_mul 2.75)
  convert r using 1 <;> try rfl
  rcases a.lt_or_gt with h|h
  · have j := h.trans b_pair
    rw [S,ite_eq_left h,ite_eq_left j]
    norm_num [h]
  rcases b.lt_or_gt with e|e
  · rw [S_mid ⟨h.le,e.le⟩,ite_eq_right h.not_gt,ite_eq_left e]
    norm_num [ramp,max_eq_left (sub_nonneg.mpr h.le)]
    ring
  rw [S_late e.le,terminal,ite_eq_right h.not_gt,ite_eq_right e.not_gt]
  norm_num [ramp,max_eq_left (sub_nonneg.mpr h.le),max_eq_left (sub_nonneg.mpr e.le)]
  ring

def major (x : ℝ) := G x - g x
def majorD (x : ℝ) := S x - v x
def minor (x : ℝ) := g x + 4.6*x^2
def minorD (x : ℝ) := v x + 9.2*x

theorem major_reg : Regular major majorD := by
  exact ⟨G_reg.1.sub g_reg.1,fun x a b c ↦
    (G_reg.2 x a b c).sub (g_reg.2 x a b c)⟩

theorem minor_reg : Regular minor minorD := by
  refine ⟨g_reg.1.add (continuous_const.mul (continuous_id.pow 2)),?_⟩
  intro x a b c
  have p := (g_reg.2 x a b c).add (((hasDerivAt_id' x).pow 2).const_mul 4.6)
  convert p using 1 <;> try rfl
  unfold minorD
  norm_num
  ring

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.major_reg
