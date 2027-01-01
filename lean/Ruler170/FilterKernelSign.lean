module

public import Ruler170.FilterClip

/-! Identificación de las filas de signo y de la diagonal con el núcleo sobre la recta. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration

namespace Panel
variable {p : Panel}

theorem exact_kernel (s : p.Sound) (a : ℝ) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    kernel p.single a (2-2*x) = p.current a x := by
  rw [p.kernel_clip _ _ (by linarith only [h.2]) (by linarith only [h.1]),
    show 1-(2-2*x) = 2*x-1 by ring,current]
  have A := intervalIntegral.integral_comp_sub_left
    (fun t ↦ p.P t*(exp (a*(t+(2-2*x)))*p.P (t+(2-2*x)))) (a:=0) (b:=2*x) (2*x-1)
  rw [sub_zero,show 2*x-1-2*x = -1 by ring] at A
  rw [← A]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [show 2*x-1-y+(2-2*x) = 1-y by ring,show 2*x-1-y = -(1-(2*x-y)) by ring,
    s.even,pair,s.turn,s.turn]
  ring

theorem plain_kernel (s : p.Sound) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    kernel p.single 0 (2-2*x) = p.K x := by
  rw [exact_kernel s _ h,p.K_pair]
  simp only [current,zero_mul,exp_zero,one_mul]

theorem inclined (s : p.Sound) (b : p.Bounds) {a : ℝ} (l : a ∈ Icc (0:ℝ) 0.22) :
    Signs p.single a 1 := by
  intro z hz
  have E : 1-z/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  have A := exact_kernel s a E
  have J := plain_kernel s E
  rw [show 2-2*(1-z/2) = z by ring] at A J
  rw [A,J]
  exact b.signs l E

theorem law_caps (s : p.Sound) {c e m : ℤ} (j : p.Contact c e m) :
    kernel p.single 0 0 ≤ (m:ℝ)/10000 ∧
    LocalContact p.single 1 ((c:ℝ)/1000) ((e:ℝ)/1000) := by
  have E := plain_kernel s (x:=1) ⟨zero_le_one,le_rfl⟩
  rw [show (2:ℝ)-2*1 = 0 by norm_num] at E
  refine ⟨E.trans_le j.1,?_⟩
  intro z hz
  have H : 1-z/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  have A := plain_kernel s H
  have J := j.2 _ H
  rw [show 2-2*(1-z/2) = z by ring] at A J
  rw [E,A]
  linarith only [J]

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.exact_kernel
#check @Ruler170.FinitePoly.Panel.inclined
#check @Ruler170.FinitePoly.Panel.law_caps
#print axioms Ruler170.FinitePoly.Panel.exact_kernel
#print axioms Ruler170.FinitePoly.Panel.inclined
#print axioms Ruler170.FinitePoly.Panel.law_caps
