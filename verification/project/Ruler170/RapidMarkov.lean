module

public import Ruler170.RapidBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-! Una desigualdad de Markov con constante 4 en un intervalo cualquiera.
Se usa una semicelda para llevar el punto de evaluación al extremo 1. -/

@[expose] public section
open Real Set Polynomial Polynomial.Chebyshev
noncomputable section
namespace Ruler170.Rapid.Control

theorem endpoint {P : ℝ[X]} {d : ℕ} (e : P.natDegree ≤ d)
    (b : ∀ x ∈ Icc (-1:ℝ) 1, |P.eval x| ≤ 1) :
    |P.derivative.eval 1| ≤ (d:ℝ)^2 := by
  have E {Q : ℝ[X]} (f : Q.natDegree ≤ d)
      (g : ∀ x ∈ Icc (-1:ℝ) 1, |Q.eval x| ≤ 1) :
      Q.derivative.eval 1 ≤ (d:ℝ)^2 := by
    have H := eval_iterate_derivative_le_of_forall_abs_le_one (k:=1)
      le_rfl (natDegree_le_iff_degree_le.mp f) g
    simpa only [Function.iterate_one,derivative_T_eval_one,Int.cast_natCast] using H
  have N := E (Q := -P) (by rwa [natDegree_neg]) (by simpa using b)
  rw [map_neg,eval_neg] at N
  exact abs_le.mpr ⟨neg_le.mp N,E e b⟩

theorem half_interval {L R x : ℝ} (a : x ∈ Icc L R) :
    ∃ c : ℝ, R-L ≤ 4*|c| ∧ ∀ y ∈ Icc (-1:ℝ) 1, c*y + (x-c) ∈ Icc L R := by
  obtain ⟨l,r⟩ := a
  rcases le_total (R-x) (x-L) with p|p
  · refine ⟨(x-L)/2,?_,?_⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ (x-L)/2)]
      linarith
    rintro y ⟨s,t⟩
    constructor <;> nlinarith only [l,r,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t),
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr s)]
  refine ⟨(x-R)/2,?_,?_⟩
  · rw [abs_of_nonpos (by linarith : (x-R)/2 ≤ 0)]
    linarith
  rintro y ⟨s,t⟩
  constructor <;> nlinarith only [l,r,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr t),
    mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr s)]

theorem markov {P : ℝ[X]} {d : ℕ} (e : P.natDegree ≤ d)
    {L R M : ℝ} (w : L < R) (m : 0 < M) (b : ∀ y ∈ Icc L R, |P.eval y| ≤ M)
    (x : ℝ) (a : x ∈ Icc L R) :
    |P.derivative.eval x| ≤ 4*(d:ℝ)^2*M/(R-L) := by
  obtain ⟨c,D,A⟩ := half_interval a
  let u : ℝ[X] := C c * X + C (x-c)
  let v : ℝ[X] := C M⁻¹ * P.comp u
  have us (y : ℝ) : u.eval y = c*y + (x-c) := by simp [u]
  have ud : u.natDegree ≤ 1 := by
    rw [show u = C (x-c) + C c * X by unfold u; rw [add_comm],natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans natDegree_X.le
  have vd : v.natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp]; simpa using Nat.mul_le_mul e ud)
  have f (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : |v.eval y| ≤ 1 := by
    rw [show v = C M⁻¹ * P.comp u by rfl,eval_mul,eval_C,eval_comp,us,abs_mul,abs_inv,
      abs_of_pos m,inv_mul_le_iff₀ m,mul_one]
    exact b _ (A y hy)
  have H := endpoint vd f
  have F : v.derivative.eval 1 = M⁻¹ * (c*P.derivative.eval x) := by
    simp [v,derivative_comp,u,eval_comp]
  rw [F,abs_mul,abs_inv,abs_of_pos m,abs_mul,inv_mul_le_iff₀ m] at H
  rw [le_div_iff₀ (sub_pos.mpr w)]
  calc
    _ ≤ |P.derivative.eval x| * (4*|c|) := mul_le_mul_of_nonneg_left D (abs_nonneg _)
    _ = 4*(|c| * |P.derivative.eval x|) := by ring
    _ ≤ 4*(M*(d:ℝ)^2) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by ring

end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.markov
