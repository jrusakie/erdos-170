module

public import Ruler170.RapidMarkov
public import Ruler170.JetEndpoint

/-! No se necesitan cotas separadas de todas las derivadas.
Se compara el resto del radio con el radio de la derivada. -/

@[expose] public section
open Real Set Polynomial Finset
noncomputable section
namespace Ruler170.Rapid.Control

def cost (P : ℝ[X]) (h : ℝ) (d : ℕ) :=
  ∑ i ∈ range (d+1), |P.coeff i| * h^i

theorem cost_succ (P : ℝ[X]) (h : ℝ) (d : ℕ) :
    cost P h (d+1) = |P.eval 0| + h * ∑ i ∈ range (d+1), |P.coeff (i+1)| * h^i := by
  rw [cost,sum_range_succ',add_comm,pow_zero,mul_one,coeff_zero_eq_eval_zero,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem cost_step (P : ℝ[X]) {h : ℝ} (a : 0 ≤ h) (d : ℕ) :
    cost P h (d+1) ≤ |P.eval 0| + h * cost P.derivative h d := by
  rw [cost_succ,cost]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ a
  apply sum_le_sum
  intro i _
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (abs_nonneg _) (by simp)) (pow_nonneg a i)

theorem covered {d : ℕ} {P : ℝ[X]} (deg : P.natDegree ≤ d)
    {L R M h u : ℝ} (a : 0 ∈ Icc L R) (w : L < R)
    (b : 0 ≤ h) (m : 0 < M) (small : 0 ≤ u) (big : u < 1)
    (ratio : 4*(d:ℝ)^2*h ≤ u*(R-L))
    (bound : ∀ y ∈ Icc L R, |P.eval y| ≤ M) :
    (1-u)*cost P h d ≤ M := by
  induction d generalizing P M with
  | zero =>
    have H := bound 0 a
    simp only [cost,zero_add,sum_range_one,pow_zero,mul_one,coeff_zero_eq_eval_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans H
  | succ d ih =>
    let K := 4*((d+1:ℕ):ℝ)^2
    have B : 0 < K*M/(R-L) := by
      have := sub_pos.mpr w
      unfold K
      positivity
    have E : P.derivative.natDegree ≤ d := (natDegree_derivative_le P).trans (by omega)
    have D : (1-u)*cost P.derivative h d ≤ K*M/(R-L) := by
      apply ih E B
      · refine le_trans ?_ ratio
        gcongr
        omega
      exact markov deg w m bound
    have V : h*(K*M/(R-L)) ≤ u*M := by
      rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr w)]
      have J : K*h ≤ u*(R-L) := ratio
      linarith only [mul_le_mul_of_nonneg_right J m.le]
    calc
      _ ≤ (1-u)*(|P.eval 0|+h*cost P.derivative h d) :=
        mul_le_mul_of_nonneg_left (cost_step P b d) (sub_nonneg.mpr big.le)
      _ = (1-u)*|P.eval 0|+h*((1-u)*cost P.derivative h d) := by ring
      _ ≤ (1-u)*M+h*(K*M/(R-L)) :=
        add_le_add (mul_le_mul_of_nonneg_left (bound 0 a) (sub_nonneg.mpr big.le))
          (mul_le_mul_of_nonneg_left D b)
      _ ≤ M := by linarith only [V]

def poly : Row → ℝ[X]
  | [] => 0
  | a::p => C (a:ℝ) + X*poly p

theorem evaluate (p : Row) (x : ℝ) : (poly p).eval x = Enclose.eval p x := by
  induction p with
  | nil => simp [poly,Enclose.eval]
  | cons a p ih => simp [poly,Enclose.eval,ih]

theorem degree_row (p : Row) : (poly p).natDegree ≤ p.length - 1 := by
  induction p with
  | nil => simp [poly]
  | cons c p ih =>
    cases p with
    | nil => simp [poly]
    | cons a t =>
      rw [poly,natDegree_C_add]
      apply natDegree_mul_le.trans
      simp only [List.length_cons,natDegree_X] at ih ⊢
      omega

theorem row_cost (p : Row) (x : ℤ) (d : ℕ) (len : p.length ≤ d+1) :
    cost (poly p) x d = (radius x p:ℝ) := by
  induction p generalizing d with
  | nil => simp [cost,poly,radius]
  | cons a p ih =>
    cases d with
    | zero =>
      have : p = [] := List.length_eq_zero_iff.mp (by simpa using len)
      simp [cost,this,poly,radius]
    | succ d =>
      have H : p.length ≤ d+1 := Nat.le_of_succ_le_succ len
      rw [cost_succ,radius,Int.cast_add,Int.cast_abs,Int.cast_mul,← ih d H]
      simp only [poly,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,coeff_add,
        coeff_C,show ∀ i : ℕ, ¬i+1 = 0 from fun _ ↦ Nat.succ_ne_zero _,ite_false,
        zero_add,coeff_X_mul,cost]

end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.covered
#print axioms Ruler170.Rapid.Control.row_cost
