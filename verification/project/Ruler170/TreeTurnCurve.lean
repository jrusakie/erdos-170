module

public import Ruler170.TreeTurnWindow

/-!
# Curvature after combining equal frequencies

A single amplitude bounds the signed combination of sine and cosine.
For the phase-free component the absolute coefficient suffices.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt Ruler170.Branches.Trees.Even

def Mode.K (m : Mode) : ℕ := m.z*m.s.k^2
def Mode.J (m : Mode) : ℕ := m.c.natAbs*m.s.k^2
def K (M : List Mode) := (M.map Mode.K).sum
def J (M : List Mode) := (M.map Mode.J).sum

def bendCost (k : ℕ) : ℤ := 3943503125000000000*k
def chargeCost (m : ℕ) : ℤ := (156027794204+10*15610178219)*10^13*m

noncomputable section

def slopeCost (k : ℕ) : ℝ := 1.261921*k

theorem bend_cost (k : ℕ) :
    (bendCost k:ℝ) = (S:ℝ)*(slopeCost k*(1/200)^2/8) := by
  norm_num [bendCost,S,slopeCost]
  ring

theorem charge_cost (m : ℕ) : (chargeCost m:ℝ) = (S:ℝ)*charge m := by
  norm_num [chargeCost,S,charge]
  ring

theorem tone_square (k : ℕ) : angle k ^ 2 ≤ 1.261921 * (k:ℝ)^2 := by
  have H : (freq/4)^2 ≤ 1.261921 := by norm_num [freq]
  unfold angle
  rw [mul_comm (k:ℝ),mul_div_right_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right H (sq_nonneg _)

theorem Mode.primary_bend {P : List Slice} {m : Mode} (e : check P m = true) :
    Bend (fun x ↦ -m.primary x) (slopeCost m.K) := by
  simp only [check,Bool.and_eq_true] at e
  obtain ⟨_,_,_,_,_,_,b⟩ := of_decide_eq_true e.1.1.1
  let z := √((m.x:ℝ)^2 + (m.y:ℝ)^2)
  have z0 : 0 ≤ z := sqrt_nonneg _
  have z1 : z ≤ m.z := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast b⟩
  obtain ⟨φ,_,a,r⟩ := polar m.x m.y
  have eq : (fun x ↦ -m.primary x) =
      fun x ↦ -z * cos (angle m.s.k*(x-1/2)+ -φ) := by
    funext x
    unfold Mode.primary planar Harmonic.c Harmonic.d
    rw [← sub_eq_add_neg,cos_sub]
    change (m.x:ℝ) = z*cos φ at a
    change (m.y:ℝ) = z*sin φ at r
    rw [a,r]
    ring
  rw [eq]
  apply ((Bend.cosine (-z)).affine (angle m.s.k) (1/2) (-φ)).mono
  rw [abs_neg,abs_of_nonneg z0]
  apply (mul_le_mul z1 (tone_square m.s.k) (sq_nonneg _) (by positivity)).trans_eq
  unfold slopeCost Mode.K
  push_cast
  ring

theorem Mode.secondary_bend (m : Mode) :
    Bend (fun x ↦ -m.secondary x) (slopeCost m.J) := by
  have d := (Bend.cosine (-(m.c:ℝ))).affine (angle m.s.k) 0 0
  simp only [sub_zero,add_zero,neg_mul,abs_neg] at d
  apply d.mono
  apply (mul_le_mul_of_nonneg_left (tone_square m.s.k) (abs_nonneg _)).trans_eq
  unfold slopeCost Mode.J
  push_cast
  rw [cast_abs]
  ring

theorem pulse_bend {P : List Slice} {M : List Mode} (e : M.all (Mode.check P) = true) :
    Bend (fun x ↦ -pulse M x) (slopeCost (K M)) := by
  induction M with
  | nil => simpa [pulse,slopeCost,K] using Bend.const 0
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    simpa only [pulse,K,List.map_cons,List.sum_cons,neg_add,slopeCost,Nat.cast_add,mul_add]
      using (Mode.primary_bend e.1).add (ih e.2)

theorem echo_bend (M : List Mode) :
    Bend (fun x ↦ -echo M x) (slopeCost (J M)) := by
  induction M with
  | nil => simpa [echo,slopeCost,J] using Bend.const 0
  | cons m ms ih =>
    simpa only [echo,J,List.map_cons,List.sum_cons,neg_add,slopeCost,Nat.cast_add,mul_add]
      using m.secondary_bend.add ih

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms bend_cost
#print axioms charge_cost
#print axioms pulse_bend
#print axioms echo_bend
