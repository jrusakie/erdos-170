module

public import Ruler170.JetChain

/-!
# Closing the right endpoint after the last pulse
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

namespace Caps

def origin : Pulse := (0,[])

def finish (c : Caps) (d : Pulse) :=
  decide (d.1 = stop) && decide (|d.2.headD 0| ≤ c.right)

theorem at_end {c : Caps} {d : Pulse} (v : c.valid) (h : c.finish d = true)
    {x : ℝ} (u : x ≤ 2) (l : edge d.1 ≤ x) :
    |E d.2 (x-edge d.1)| ≤ (c.target x:ℝ) := by
  simp only [finish,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.1,end_value] at l
  have K : E d.2 0 = (d.2.headD 0:ℝ) := by
    cases d.2 with
    | nil => simp [E,val]
    | cons a p => exact E_zero _ _
  rw [h.1,end_value,le_antisymm u l,sub_self,K]
  have V : |d.2.headD 0| ≤ c.target 2 := by
    apply h.2.trans
    unfold target
    split
    · exact v.1.trans v.2
    split <;> [exact v.1;exact le_rfl]
  exact_mod_cast V

theorem whole {c : Caps} {u : Train} {d : Pulse} (v : c.valid) (n : u.length ≤ 1000)
    (h : c.scan origin u d = true) (e : c.finish d = true)
    {x : ℝ} (z : x ∈ Icc (edge xstart) 2) :
    |read u x| ≤ (c.target x:ℝ) + 1e63 := by
  have L : edge origin.1 ≤ x :=
    (edge_le.mpr (Nat.zero_le _)).trans z.1
  have K := estimate v h z L (at_end v e z.2)
  have E₀ : E origin.2 (x-edge origin.1) = 0 := rfl
  rw [E₀,zero_add] at K
  have N : (u.length:ℝ) ≤ 1000 := by exact_mod_cast n
  exact K.trans (by linarith only [N])

end Caps

def hCaps : Caps := ⟨181*10^174-10^130,2*10^174-10^130,2225*10^133-10^130⟩
def vCaps : Caps := ⟨12*10^175-10^130,12*10^175-10^130,10^148-10^130⟩
def pCaps : Caps := ⟨84*10^175-10^130,84*10^175-10^130,263*10^135-10^130⟩

def Bounds (c : Caps) (u : Train) :=
  ∀ x ∈ Icc (edge xstart) 2, |read u x| ≤ (c.target x:ℝ) + 1e63

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Caps.whole
