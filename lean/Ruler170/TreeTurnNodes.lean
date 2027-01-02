module

public import Ruler170.TreeTurnCurve

/-!
# Shared samples on frequency columns

The cosine and sine of the centred argument and the cosine of the
uncentred argument are independent of the leaf and its phases.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt Ruler170.Branches.Trees.Even

def arg (k j : ℕ) : ℤ := ((k*Fnum:ℕ):ℤ)*((j:ℤ)-100)
def co (k j : ℕ) := cs (arg k j) (Fden*200)
def si (k j : ℕ) := sn (arg k j) (Fden*200)
def flat (k j : ℕ) := cs (k*Fnum*j) (Fden*200)

def Mode.one (m : Mode) (j : ℕ) : ℤ := m.x*co m.s.k j + m.y*si m.s.k j
def Mode.two (m : Mode) (j : ℕ) : ℤ := m.c*flat m.s.k j
def Mode.fee₁ (m : Mode) : ℤ := (|m.x|+2*|m.y|)*tol
def Mode.fee₂ (m : Mode) : ℤ := |m.c| * tol

def sum₁ (M : List Mode) (j : ℕ) := (M.map (fun m ↦ m.one j)).sum
def sum₂ (M : List Mode) (j : ℕ) := (M.map (fun m ↦ m.two j)).sum
def fee₁ (M : List Mode) := (M.map Mode.fee₁).sum
def fee₂ (M : List Mode) := (M.map Mode.fee₂).sum

noncomputable section

variable {k j : ℕ} (a : k ≤ 40) (b : j ≤ 200)
include a b

theorem arg_bound : (arg k j).natAbs ≤ 60*(Fden*200) := by
  rw [arg,Int.natAbs_mul,Int.natAbs_natCast]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right Fnum a)
    (show ((j:ℤ)-100).natAbs ≤ 100 by omega)).trans
  decide

omit a b in
theorem arg_eq (k j : ℕ) :
    (arg k j:ℝ)/((Fden*200:ℕ):ℝ) = angle k*(tick j-1/2) := by
  rw [arg,angle_eq,tick]
  push_cast
  have := Fpos
  field_simp
  ring

theorem co_error :
    |(co k j:ℝ) - (S:ℝ)*Harmonic.c (angle k) (tick j)| ≤ tol := by
  have H := cs_error (by decide : 0 < Fden*200)
    ((arg_bound a b).trans (show 60*(Fden*200) ≤ 64*(Fden*200) by decide))
  rw [arg_eq] at H
  exact H

theorem si_error :
    |(si k j:ℝ) - (S:ℝ)*Harmonic.d (angle k) (tick j)| ≤ 2*(tol:ℝ) := by
  have H := sn_error (by decide : 0 < Fden*200) (arg_bound a b)
  rw [arg_eq] at H
  exact H

theorem flat_error :
    |(flat k j:ℝ) - (S:ℝ)*score (angle k) (tick j)| ≤ tol := by
  have P : ((k:ℤ)*Fnum*j).natAbs ≤ 64*(Fden*200) := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right Fnum a) b).trans (by decide)
  have H := cs_error (by decide : 0 < Fden*200) P
  have E : (((k:ℤ)*Fnum*j:ℤ):ℝ)/((Fden*200:ℕ):ℝ) = angle k*tick j := by
    rw [angle_eq,tick]
    push_cast
    have := Fpos
    field_simp
  rw [E] at H
  exact H

omit a b
variable {P : List Slice}

theorem upper_sample {z w : ℤ} {s : ℝ} (H : |(z:ℝ)-(S:ℝ)*s| ≤ w) (r : ℤ) :
    (S:ℝ)*((r:ℝ)*s) ≤ r*(z:ℝ) + |(r:ℝ)| * w := by
  have E := mul_le_mul_of_nonneg_left H (abs_nonneg (r:ℝ))
  rw [← abs_mul] at E
  linarith only [(abs_le.mp E).1]

theorem Mode.at_tick {m : Mode} (e : check P m = true) (h : j ≤ 200) :
    (S:ℝ)*m.primary (tick j) ≤ (m.one j:ℝ)+m.fee₁ ∧
    (S:ℝ)*m.secondary (tick j) ≤ (m.two j:ℝ)+m.fee₂ := by
  simp only [check,Bool.and_eq_true] at e
  have k := (of_decide_eq_true e.1.1.1).2.1
  have C := upper_sample (co_error k h) m.x
  have D := upper_sample (w := 2*(tol:ℤ)) (by simpa using si_error k h :
    |(si m.s.k j:ℝ)-(S:ℝ)*Harmonic.d (angle m.s.k) (tick j)| ≤ ((2*(tol:ℤ):ℤ):ℝ)) m.y
  have F := upper_sample (flat_error k h) m.c
  unfold primary secondary planar axial one two fee₁ fee₂
  push_cast at C D F ⊢
  constructor
  · linarith only [C,D]
  exact F

theorem samples {M : List Mode} (e : M.all (Mode.check P) = true) (h : j ≤ 200) :
    (S:ℝ)*pulse M (tick j) ≤ (sum₁ M j:ℝ)+fee₁ M ∧
    (S:ℝ)*echo M (tick j) ≤ (sum₂ M j:ℝ)+fee₂ M := by
  induction M with
  | nil => simp [pulse,echo,sum₁,sum₂,fee₁,fee₂]
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    obtain ⟨l,r⟩ := Mode.at_tick e.1 h
    obtain ⟨a,b⟩ := ih e.2
    simp only [pulse,echo,sum₁,sum₂,fee₁,fee₂,List.map_cons,List.sum_cons,Int.cast_add] at a b ⊢
    constructor
    · linarith only [a,l]
    linarith only [b,r]

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms co_error
#print axioms si_error
#print axioms flat_error
#print axioms samples
