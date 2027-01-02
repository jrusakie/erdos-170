module

public import Ruler170.StripMoment

/-! Lectura de los coeficientes redondeados de las series trigonométricas en base binaria. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def grid64 : ℤ := 2^64

theorem grid_pos : 0 < (grid64:ℝ) := by norm_num [grid64]

def lead (p : Panel) (Z : ℕ) (j k i : ℕ) :=
  (-1:ℝ)^i * ((Z:ℝ)^(2*i+j)/((2*i+j).factorial:ℝ)) * p.ordinary (2*i+j+k)

def read (p : Panel) (Z j k i : ℕ) : Ratio :=
  let q := moment p (2*i+j+k)
  ⟨(-1:ℤ)^i*(Z:ℤ)^(2*i+j)*q.num, (2*i+j).factorial*q.den⟩

def Ratio.close (q : Ratio) (a : ℤ) := decide (|grid64*q.num-a*q.den| ≤ q.den)

theorem close_le {p : Panel} (s : p.Sound) {Z j k i : ℕ} {a : ℤ}
    (h : (read p Z j k i).close a = true) :
    |lead p Z j k i - a/(grid64:ℝ)| ≤ 1/(grid64:ℝ) := by
  obtain ⟨D,E⟩ := moment_spec s (2*i+j+k)
  have F : 0 < ((2*i+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have B := grid_pos
  have K : |(grid64:ℝ)*(read p Z j k i).num-a*(read p Z j k i).den| ≤
      ((read p Z j k i).den:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  simp only [read,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_natCast,Int.cast_one] at K
  rw [lead,E,abs_le]
  rw [abs_le] at K
  constructor <;> field_simp <;> linarith only [K.1,K.2]

def check (p : Panel) (Z j k : ℕ) : ℕ → List ℤ → Bool
  | _,[] => true
  | i,a::q => (read p Z j k i).close a && check p Z j k (i+1) q

def seriesAt (p : Panel) (Z j k i n : ℕ) (t : ℝ) :=
  ∑ l ∈ range n, lead p Z j k (i+l)*t^l

theorem check_le {p : Panel} (s : p.Sound) {Z j k i : ℕ} {q : List ℤ}
    (h : check p Z j k i q = true) {t : ℝ} (u : t ∈ Set.Icc (0:ℝ) 1) :
    |seriesAt p Z j k i q.length t - eval q t/(grid64:ℝ)| ≤ q.length/(grid64:ℝ) := by
  induction q generalizing i with
  | nil => simp [eval,seriesAt]
  | cons a q ih =>
    rw [check,Bool.and_eq_true] at h
    have H := close_le s h.1
    have B := (ih h.2).trans' (mul_le_of_le_one_left (abs_nonneg _) u.2)
    have E : seriesAt p Z j k i (a::q).length t =
        lead p Z j k i+t*seriesAt p Z j k (i+1) q.length t := by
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

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.close_le
#check @Ruler170.FinitePoly.Strip.check_le
#print axioms Ruler170.FinitePoly.Strip.close_le
#print axioms Ruler170.FinitePoly.Strip.check_le
