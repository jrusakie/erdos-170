module

public import Ruler170.RapidTraces
public import Ruler170.RapidLayout
public import Mathlib.Data.Nat.Log

/-! Clearing denominators and changing variables on a common integer grid. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial Enclose

def entries : Poly → List ℚ
  | .nil => []
  | .cons a p => a :: entries p

def rationals : Curve → List ℚ
  | [] => []
  | j::f => j.cut.x :: (entries j.p ++ rationals f)

def degreeBound : Curve → ℕ
  | [] => 0
  | j::f => max (entries j.p).length (degreeBound f)

def denominator : List ℚ → ℕ
  | [] => 1
  | a::l => Nat.lcm a.den (denominator l)

theorem denominator_pos (l : List ℚ) : 0 < denominator l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons a l ih => exact Nat.lcm_pos a.den_pos ih

theorem denominator_spec (l : List ℚ) : ∀ a ∈ l, a.den ∣ denominator l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [denominator,List.forall_mem_cons]
    exact ⟨Nat.dvd_lcm_left _ _,fun a h ↦ (ih a h).trans (Nat.dvd_lcm_right _ _)⟩

def scaled (M : ℕ) (a : ℚ) : ℤ := a.num * (M/a.den:ℕ)

theorem scaled_val {M : ℕ} {a : ℚ} (h : a.den ∣ M) :
    (scaled M a:ℝ) = M*(a:ℝ) := by
  have P : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have H : ((M/a.den:ℕ):ℝ)*a.den = (M:ℝ) := by exact_mod_cast Nat.div_mul_cancel h
  rw [scaled,Int.cast_mul,Int.cast_natCast,Rat.cast_def,← mul_div_assoc]
  exact (eq_div_iff P.ne').mpr (by rw [mul_assoc,H,mul_comm])

def depth (m : ℕ) := (Nat.log 2 (32*(2*m+1)^2)).succ

theorem depth_ratio (m : ℕ) : 32*(2*(m:ℝ)+1)^2 ≤ 2^depth m := by
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (32*(2*m+1)^2)).le

def factor (m : ℕ) := 10000*2^depth m
def width (m M : ℕ) := factor m * M
def knot (m M : ℕ) (a : ℚ) := (factor m:ℤ)*scaled M a

theorem width_pos {M : ℕ} (h : 0 < M) (m : ℕ) : 0 < width m M := by
  unfold width factor
  positivity

theorem knot_val {M : ℕ} {a : ℚ} (h : a.den ∣ M) (m : ℕ) :
    (knot m M a:ℝ) = width m M*(a:ℝ) := by
  rw [knot,Int.cast_mul,Int.cast_natCast,scaled_val h,width,Nat.cast_mul,mul_assoc]

theorem knot_dvd (m M : ℕ) (a : ℚ) : (2:ℤ)^depth m ∣ knot m M a := by
  rw [knot,factor]
  push_cast
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem width_dvd (m M : ℕ) : (10000:ℤ)*2^depth m ∣ (width m M:ℤ) := by
  rw [width,factor]
  push_cast
  exact dvd_mul_right _ _

theorem scaled_eval {M : ℕ} (p : Poly) (h : ∀ a ∈ entries p, a.den ∣ M) (x : ℝ) :
    eval ((entries p).map (scaled M)) x = M * p.val x := by
  induction p with
  | nil => exact (mul_zero (M:ℝ)).symm
  | cons a p ih =>
    rw [entries,List.forall_mem_cons] at h
    change (scaled M a:ℝ) + x * eval ((entries p).map (scaled M)) x =
      M * ((a:ℝ) + x * Poly.val p x)
    rw [scaled_val h.1,ih h.2]
    ring

theorem expand_eval (d m : ℕ) (p : Rapid.Row) (l : p.length ≤ m+1) (x : ℝ) :
    eval (expand d m p) (d*x) = (d:ℝ)^m * eval p x := by
  induction p generalizing m with
  | nil => exact (mul_zero _).symm
  | cons a p ih =>
    rw [List.length_cons,Nat.succ_le_succ_iff] at l
    cases m with
    | zero =>
      have e : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
      simp [e,expand,eval]
    | succ m =>
      rw [expand,eval,eval,Nat.succ_sub_one,ih m l,pow_succ]
      push_cast
      ring

end Ruler170.Rapid.Construct
open Ruler170.Rapid.Construct
#print axioms scaled_val
#print axioms depth_ratio
#print axioms expand_eval
