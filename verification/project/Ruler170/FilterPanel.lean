module

public import Ruler170.FilterFactorial

/-! Tablas en coordenadas del solapamiento. Las integrales comparten una escala positiva. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

structure Panel where
  d : ℤ
  m : ℤ
  main : List ℤ
  flip : List ℤ
  sqr : List ℤ
  a0 : List ℤ
  a2 : List ℤ
  a4 : List ℤ

def overlap (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  ∫ y in (0:ℝ)..2*x, y^j*f y*f (2*x-y)

def area (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, (f y)^2

namespace Panel
variable (p : Panel)

def valid :=
  decide (0 < p.d ∧ 0 < p.m) &&
  equal (insert (C 0-X) p.main) (code p.main) &&
  equal (insert (C 1-X) p.main) (code p.flip) &&
  primitive p.flip p.sqr p.m &&
  conv p.flip p.flip p.a0 p.m &&
  conv (0::0::p.flip) p.flip p.a2 p.m &&
  conv (0::0::0::0::p.flip) p.flip p.a4 p.m

def P (t : ℝ) := eval p.main t / p.d
def F (t : ℝ) := eval p.flip t / p.d
def scale : ℤ := p.m*p.d^2

theorem P_cont : Continuous p.P := (eval_cont _).div_const _
theorem F_cont : Continuous p.F := (eval_cont _).div_const _

structure Sound : Prop where
  dpos : 0 < (p.d:ℝ)
  pos : 0 < (p.scale:ℝ)
  even : ∀ t, p.P (-t) = p.P t
  turn : ∀ t, p.F t = p.P (1-t)
  square : ∀ t, eval (0::p.sqr) t = p.scale * area p.F t
  zero : ∀ x, eval p.a0 (2*x) = p.scale * overlap p.F 0 x
  two : ∀ x, eval p.a2 (2*x) = p.scale * overlap p.F 2 x
  four : ∀ x, eval p.a4 (2*x) = p.scale * overlap p.F 4 x

private theorem meets (D : 0 < (p.d:ℝ)) (b c : List ℤ) (j : ℕ)
    (w : ∀ y, eval b y = y^j*eval p.flip y)
    (s : conv b p.flip c p.m = true) (x : ℝ) :
    eval c (2*x) = p.scale * overlap p.F j x := by
  rw [← conv_eq s,overlap,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [w,F,scale,Int.cast_mul,Int.cast_pow]
  field_simp

theorem sound (h : p.valid = true) : p.Sound := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨d,m⟩,s⟩,v⟩,a⟩,k⟩,y⟩,u⟩ := h
  have D : 0 < (p.d:ℝ) := by exact_mod_cast d
  refine ⟨D,?_,?_,?_,?_,p.meets D _ _ 0 (by simp) k,p.meets D _ _ 2 ?_ y,p.meets D _ _ 4 ?_ u⟩
  · unfold scale
    exact_mod_cast mul_pos m (sq_pos_of_pos d)
  · intro t
    have H := (insert_rep ((rep_C t 0).minus (rep_X t)) p.main).eq (rep t p.main) s
    simp only [Int.cast_zero,zero_sub] at H
    rw [P,P,H]
  · intro t
    have H := (insert_rep ((rep_C t 1).minus (rep_X t)) p.main).eq (rep t p.flip) v
    rw [Int.cast_one] at H
    rw [P,F,H]
  · intro t
    rw [← primitive_eq a,area,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [F,scale,Int.cast_mul,Int.cast_pow]
    field_simp
  · intro t
    simp only [eval,Int.cast_zero,zero_add]
    ring
  intro t
  simp only [eval,Int.cast_zero,zero_add]
  ring

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.sound
#print axioms Ruler170.FinitePoly.Panel.sound
