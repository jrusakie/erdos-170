module

public import Ruler170.GapAvoid

/-! Paso de un salto acotado de la segunda derivada a una desigualdad de traslaciones. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

def Link (f g : ℝ → ℝ) :=
  ∀ x : ℝ, x ≠ 0 → x ≠ b₀ → HasDerivAt f (g x) x

def Speed (g : ℝ → ℝ) (h L J : ℝ) :=
  ∀ x y : ℝ, -0.16 ≤ x → x ≤ y → y ≤ h → g y - g x ≤ L*(y-x)+J

theorem speed_integral {g k : ℝ → ℝ} (hg : Continuous g) (d : Link g k)
    {t h L J : ℝ} (u : Speed k h L J) (ht : 0 < t) (ht' : 0.11 + t ≤ h)
    {x y : ℝ} (hx : -0.11 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.11) :
    (g (y+t) - g y) - (g (x+t) - g x) ≤ (L*t+J)*(y-x) := by
  let G := fun v : ℝ ↦ (L*t+J)*v + g v - g (v+t)
  have H : G x ≤ G y := by
    apply increasing_avoiding (by unfold G; fun_prop) [0,b₀,-t,b₀-t] hxy
    intro v hv hn
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    have l := d v hn.1 hn.2.1
    have r := d (v+t) (fun e ↦ hn.2.2.1 (by linarith only [e]))
      (fun e ↦ hn.2.2.2 (by linarith only [e]))
    have b := u v (v+t) (by linarith only [hx,hv.1]) (by linarith only [ht])
      (by linarith only [hy,hv.2,ht'])
    exact ⟨_,(((hasDerivAt_id' v).const_mul _).add l).sub
      (r.comp v ((hasDerivAt_id' v).add_const t)), by norm_num; linarith only [b]⟩
  unfold G at H
  linarith only [H]

theorem differenced {f g k : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (df : Link f g) (dg : Link g k) {t h L J : ℝ} (u : Speed k h L J)
    (ht : 0 < t) (ht' : 0.11 + t ≤ h) {s : ℝ} (hs : s ∈ Icc (-0.11:ℝ) 0.11) :
    2*(f 0 - f t) - (L*t+J)*s^2 ≤ f s - f (s+t) + (f (-s) - f (-s+t)) := by
  let F := fun v : ℝ ↦ f v - f (v+t)
  have d : ∀ x : ℝ, x ≠ 0 → x ≠ b₀ → x ≠ -t → x ≠ b₀-t →
      HasDerivAt F (g x - g (x+t)) x := by
    intro x h₁ h₂ h₃ h₄
    have r := df (x+t) (fun e ↦ h₃ (by linarith only [e]))
      (fun e ↦ h₄ (by linarith only [e]))
    have A := (df x h₁ h₂).sub (r.comp x ((hasDerivAt_id' x).add_const t))
    rw [mul_one] at A
    exact A
  have H : 2*F 0 - (L*t+J)*s^2 - 0*|s| ≤ F (0+s) + F (0-s) := by
    apply symm_sum (by unfold F; fun_prop) [0,b₀,-t,b₀-t,-b₀,t,t-b₀]
    intro v hv hn
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    rw [zero_add,zero_sub]
    obtain ⟨a,b,c,e,i,j,m⟩ := hn
    refine ⟨_,_,d v a b c e,d (-v) (neg_ne_zero.mpr a) (fun w ↦ i (by linarith only [w]))
      (fun w ↦ j (by linarith only [w])) (fun w ↦ m (by linarith only [w])),?_⟩
    have hv' := hv.2.trans_le (abs_le.mpr hs)
    have U := speed_integral hg dg u ht ht' (x := -v) (y := v)
      (by linarith only [hv']) (by linarith only [hv.1]) hv'.le
    linarith only [U]
  simpa only [F,zero_add,zero_sub,zero_mul,sub_zero] using H

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.speed_integral
#check @Gap.differenced
#print axioms Gap.speed_integral
#print axioms Gap.differenced
