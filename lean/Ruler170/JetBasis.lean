module

public import Ruler170.JetProduct

/-!
# From local power series to translated functions on the line
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

abbrev Pulse := ℕ × List ℤ
abbrev Train := List Pulse

def atom (v : Pulse) (x : ℝ) :=
  if edge v.1 ≤ x then E v.2 (x-edge v.1) else 0
def read (u : Train) (x : ℝ) := (u.map (fun v ↦ atom v x)).sum
def conv (f g : ℝ → ℝ) (t : ℝ) := ∫ x, f x * g (t-x)
def join (v w : Pulse) : Pulse := (v.1+w.1,times v.2 w.2)

theorem read_cons (v : Pulse) (u : Train) (x : ℝ) :
    read (v::u) x = atom v x + read u x := by simp [read]

theorem read_nil (x : ℝ) : read [] x = 0 := rfl

theorem point_add (a b : ℕ) : edge (a+b) = edge a + edge b := by
  rw [edge,Nat.cast_add,add_div]
  rfl

theorem clipped (v w : Pulse) (t : ℝ) :
    (fun x ↦ atom v x * atom w (t-x)) =
    (Icc (edge v.1) (t-edge w.1)).indicator
      (fun x ↦ E v.2 (x-edge v.1) * E w.2 (t-x-edge w.1)) := by
  funext x
  by_cases a : edge v.1 ≤ x
  · rw [atom,ite_eq_left a]
    by_cases b : edge w.1 ≤ t-x
    · rw [atom,ite_eq_left b,indicator_of_mem
        (show x ∈ Icc (edge v.1) (t-edge w.1) from ⟨a,by linarith⟩)]
    rw [atom,ite_eq_right b,mul_zero,indicator_of_notMem
      (show x ∉ Icc (edge v.1) (t-edge w.1) from fun k ↦ b (by linarith only [k.2]))]
  rw [atom,ite_eq_right a,zero_mul,indicator_of_notMem
    (show x ∉ Icc (edge v.1) (t-edge w.1) from fun h ↦ a h.1)]

theorem pair_int (v w : Pulse) (t : ℝ) :
    Integrable (fun x ↦ atom v x * atom w (t-x)) := by
  rw [clipped,integrable_indicator_iff measurableSet_Icc]
  exact (((E_cont _).comp (continuous_id.sub continuous_const)).mul
    ((E_cont _).comp ((continuous_const.sub continuous_id).sub continuous_const))).integrableOn_Icc

theorem atom_conv (v w : Pulse) (t : ℝ) :
    conv (atom v) (atom w) t = atom (join v w) t := by
  rw [conv,clipped,integral_indicator measurableSet_Icc,atom,join]
  simp only [point_add]
  split
  · next a =>
    have l : edge v.1 ≤ t-edge w.1 := by linarith
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le l]
    have F (x : ℝ) : E v.2 (x-edge v.1) * E w.2 (t-x-edge w.1) =
        (fun y ↦ E v.2 y * E w.2 (t-(edge v.1+edge w.1)-y)) (x-edge v.1) := by
      rw [show t-x-edge w.1 = t-(edge v.1+edge w.1)-(x-edge v.1) by ring]
    simp_rw [F]
    rw [intervalIntegral.integral_comp_sub_right
      (fun y ↦ E v.2 y * E w.2 (t-(edge v.1+edge w.1)-y)) (edge v.1),sub_self,
      show t-edge w.1-edge v.1 = t-(edge v.1+edge w.1) by ring,product]
  next a =>
    rw [Icc_eq_empty_of_lt (by linarith : t-edge w.1 < edge v.1),setIntegral_empty]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.atom_conv
