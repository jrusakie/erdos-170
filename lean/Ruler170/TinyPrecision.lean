module

public import Ruler170.TinyEnergy

/-! La estimación de la serie en [0,1] sólo necesita el denominador positivo del polinomio. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

theorem measured {p : Panel} (s : 0 < (p.d:ℝ)) (j : ℕ) :
    0 < ((moment p j).den:ℝ) ∧ p.ordinary j = (moment p j).num / ((moment p j).den:ℝ) := by
  simp only [moment,Int.cast_mul,Int.cast_ofNat]
  refine ⟨mul_pos s (total_den p.main j),?_⟩
  simp only [Panel.ordinary,Panel.P,div_mul_eq_mul_div]
  rw [intervalIntegral.integral_div,total_value]
  ring

theorem grid_close {p : Panel} (s : 0 < (p.d:ℝ)) {Z j k i : ℕ} {a : ℤ}
    (h : (Strip.read p Z j k i).close a = true) :
    |Strip.lead p Z j k i - a/(grid64:ℝ)| ≤ 1/(grid64:ℝ) := by
  obtain ⟨D,E⟩ := measured s (2*i+j+k)
  have F : 0 < ((2*i+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have B := grid_pos
  have K : |(grid64:ℝ)*(Strip.read p Z j k i).num-a*(Strip.read p Z j k i).den| ≤
      ((Strip.read p Z j k i).den:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  simp only [Strip.read,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_natCast,Int.cast_one] at K
  rw [Strip.lead,E,abs_le]
  rw [abs_le] at K
  constructor <;> field_simp <;> linarith only [K.1,K.2]

theorem grid_ok {p : Panel} (s : 0 < (p.d:ℝ)) {Z j k i : ℕ} {q : List ℤ}
    (h : Strip.check p Z j k i q = true) {t : ℝ} (u : t ∈ Set.Icc (0:ℝ) 1) :
    |seriesAt p Z j k i q.length t - eval q t/(grid64:ℝ)| ≤ q.length/(grid64:ℝ) := by
  induction q generalizing i with
  | nil => simp [eval,seriesAt]
  | cons a q ih =>
    rw [Strip.check,Bool.and_eq_true] at h
    have H := grid_close s h.1
    have B := (ih h.2).trans' (mul_le_of_le_one_left (abs_nonneg _) u.2)
    have E : seriesAt p Z j k i (a::q).length t =
        Strip.lead p Z j k i+t*seriesAt p Z j k (i+1) q.length t := by
      rw [seriesAt,List.length_cons,Finset.sum_range_succ',seriesAt,Finset.mul_sum]
      simp only [pow_zero,mul_one,add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show i+(m+1)=i+1+m by omega,pow_succ]
      ring
    rw [E,eval,List.length_cons,Nat.cast_succ,
        show (a+ t * eval q t)/(grid64:ℝ) = a/(grid64:ℝ)+t*(eval q t/(grid64:ℝ)) by ring,
        add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg u.1,add_div,add_comm ((q.length:ℝ)/(grid64:ℝ))]
    exact add_le_add H B

theorem grid_precision {p : Panel} (s : 0 < (p.d:ℝ)) (b : p.modulus 0 ≤ 1.1)
    {Z j k : ℕ} (a : j ≤ 1) {u : List ℤ} (h : calibrated p Z j k u = true)
    {y : ℝ} (g : y ∈ Set.Icc (0:ℝ) 1) :
    |tone p j k (Z*y) - y^j * realGrid u (y^2)| ≤ 2e-10 := by
  simp only [calibrated,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨H,d,q,t⟩ := h
  have l := g.1
  have m : (Z:ℝ)*y ≤ Z := mul_le_of_le_one_right (Nat.cast_nonneg _) g.2
  have J : (Z:ℝ) ≤ 2*u.length+1 := by exact_mod_cast q
  have K : 0 ≤ (Z:ℝ)*y := by positivity
  have e := (poly_error p a k K (m.trans J)).trans
    (mul_le_mul b (tail_term t K m) (by unfold Strip.term; positivity) (by norm_num))
  rw [series_eq] at e
  have r := grid_ok s H (t:=y^2) ⟨sq_nonneg _,pow_le_one₀ l g.2⟩
  have P : |y^j*seriesAt p Z j k 0 u.length (y^2)-y^j*realGrid u (y^2)| ≤ 1e-11 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg l j)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ l g.2)).trans
    refine r.trans ((div_le_iff₀ grid_pos).mpr ?_)
    exact (show (u.length:ℝ) ≤ 200 by exact_mod_cast d).trans (by norm_num [grid64])
  apply (abs_sub_le _ (y^j*seriesAt p Z j k 0 u.length (y^2)) _).trans
  linarith only [e,P]


theorem square_mod : squareQ.tab.modulus 0 ≤ 1.1 := by
  have H (t : ℝ) : |squareQ.tab.P t*t^0| = (Q 0 t)^2 := by
    change |squareQ.profile t*t^0| = _
    rw [squareQ_spec,profile_eq,pow_zero,mul_one,abs_of_nonneg (sq_nonneg _)]
  simp only [Panel.modulus,H]
  linarith only [q_norm]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.grid_precision
#check @Ruler170.FinitePoly.Tiny.square_mod
#print axioms Ruler170.FinitePoly.Tiny.grid_precision
#print axioms Ruler170.FinitePoly.Tiny.square_mod
