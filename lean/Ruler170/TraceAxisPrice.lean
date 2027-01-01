module

public import Ruler170.TraceAxisStep

/-! Precio completo de una señal. Las dos direcciones pueden ser escalones
    aunque la señal no lo sea. -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Shares
open Ruler170.Spectral Ruler170.Borel

theorem shift_energy {u f : ℝ → ℝ} (e : Signal u) (g : Signal f)
    (n : dot u u = 1) (s : ℝ) :
    Spectral.weight (f-s • u) = Spectral.weight f - 2*s*dot u f + s^2 := by
  have H := scaled s e
  rw [← square,dot_sub (g.sub H) g H,symm _ f,symm _ (s • u),
    dot_sub g g H,dot_sub H g H,square,dot_mul,symm f u,dot_mul,
    mul_dot,mul_dot,n]
  ring

theorem Axes.trial (A : Axes) {f : ℝ → ℝ} (h : Signal f) (s t : ℝ) :
    Spectral.weight (f-s • A.u-t • A.v) =
      Spectral.weight (A.away f) + (dot A.u f - s)^2 + (dot A.v f - t)^2 := by
  rw [shift_energy A.two (h.sub (scaled _ A.one)) A.vv,
    shift_energy A.one h A.uu,dot_sub A.two h (scaled _ A.one),dot_mul,
    symm A.v A.u,A.uv,A.energy h]
  ring

theorem scalar_square {r v : ℝ} (h : 0 < r) (p : 0 < v) (a s : ℝ) :
    (a-s)^2/(4*r) + s^2/(4*v) =
      a^2/(4*(r+v)) + (v*a-(r+v)*s)^2 / (4*r*v*(r+v)) := by
  have E : 0 < r+v := by positivity
  field_simp
  ring

namespace Share
variable (p : Share) (A : Axes) {f : ℝ → ℝ}

theorem cost_trial (x : 0 < p.x) (y : 0 < p.y) (h : Signal f) (s t : ℝ) :
    p.cost A f ≤ Spectral.weight (f-s • A.u-t • A.v)/(4*p.r) +
      s^2/(4*p.x)+t^2/(4*p.y) := by
  have u := scalar_square p.base x (dot A.u f) s
  have v := scalar_square p.base y (dot A.v f) t
  have r := p.base
  have a : 0 ≤ (p.x*dot A.u f - (p.r+p.x)*s)^2 / (4*p.r*p.x*(p.r+p.x)) := by positivity
  have b : 0 ≤ (p.y*dot A.v f - (p.r+p.y)*t)^2 / (4*p.r*p.y*(p.r+p.y)) := by positivity
  rw [cost,A.trial h,add_div,add_div]
  linarith only [u,v,a,b]

theorem cost_min (x : 0 < p.x) (y : 0 < p.y) (h : Signal f) :
    ∃ s t : ℝ, p.cost A f = Spectral.weight (f-s • A.u-t • A.v)/(4*p.r) +
      s^2/(4*p.x)+t^2/(4*p.y) := by
  let s := p.x*dot A.u f / (p.r+p.x)
  let t := p.y*dot A.v f / (p.r+p.y)
  have u := scalar_square p.base x (dot A.u f) s
  have v := scalar_square p.base y (dot A.v f) t
  have r := p.base
  have U : (p.r+p.x)*s = p.x*dot A.u f := mul_div_cancel₀ _ (by positivity)
  have V : (p.r+p.y)*t = p.y*dot A.v f := mul_div_cancel₀ _ (by positivity)
  rw [U,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at u
  rw [V,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at v
  refine ⟨s,t,?_⟩
  rw [cost,A.trial h,add_div,add_div]
  linarith only [u,v]

/-- Si se permite un incremento nulo, la división por cero en Lean haría
    gratuito quitar una dirección entera. -/
theorem zero_charge_fails :
    let q : Share := ⟨1,0,1,by norm_num,le_rfl,by norm_num⟩
    Spectral.weight (A.u-(1:ℝ) • A.u-(0:ℝ) • A.v)/(4*q.r) +
      1^2/(4*q.x)+0^2/(4*q.y) < q.cost A A.u := by
  dsimp only [cost]
  rw [A.trial A.one,A.energy A.one,← square,A.uu,symm A.v A.u,A.uv]
  norm_num

end Share
end Ruler170.Shares

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel Ruler170.Shares

theorem dot_low (d : Cell → ℝ) {f : ℝ → ℝ} (h : Signal f) :
    dot (Forms.step d) (Forms.low f) = dot (Forms.step d) f := by
  rw [Shares.symm,Shares.symm (Forms.step d) f,against_step d (low_frame f).signal,
    against_step d h,Forms.low,step_coeff]

theorem Valid.cost_split {z y : ℕ} (e : Valid z y) (p : Share)
    {f : ℝ → ℝ} (h : Signal f) :
    p.cost e.axes f = p.cost e.axes (Forms.low f) + Spectral.rest f / (4*p.r) := by
  rw [Share.cost,Share.cost,e.axes.energy h,e.axes.energy (low_frame f).signal,low_weight]
  simp only [Valid.axes,dot_low _ h,Spectral.rest]
  ring

theorem price_split (p : Share) {L : Signals} (h : Shares.Valid L) :
    p.price chosen L = p.price chosen (fun i ↦ Forms.low (L i)) +
      (∑ i, Spectral.rest (L i)) / (4*p.r) := by
  rw [Share.price,Share.price,Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ orthogonal_pair.cost_split p (h i)

end Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Shares Ruler170.Wirtinger.Trace.IntegerAxes
#check @Share.cost_trial
#check @price_split
#print axioms Share.cost_trial
#print axioms Share.cost_min
#print axioms Share.zero_charge_fails
#print axioms price_split
