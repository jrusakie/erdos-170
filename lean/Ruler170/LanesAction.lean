module

public import Ruler170.LanesMatrix

/-!
# The signed action recovered from its two nonnegative parts
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

namespace Data

variable {d : Data} {x y i : ℕ}

theorem read_act (h : d.valid = true) (p : power x 400) :
    Reads (d.act x) (d.action x) cap := by
  have E : Reads x (digit x) S := fun j _ ↦ ⟨rfl,(p.2 j).le⟩
  have l := Nat.mul_le_mul_right S (good h).1
  have r := E.scale (lt_of_le_of_lt l (by decide +kernel : S*S < R))
  have a : Reads (d.z*x) (fun j ↦ d.z*digit x j) (S*S) :=
    fun j hj ↦ ⟨(r j hj).1,(r j hj).2.trans l⟩
  have b := a.add (triangular h p) (by decide +kernel)
  have c := b.add (reflected h p) (by decide +kernel)
  apply c.cut.change
  intro j _
  simp only [product,action,digitM,mul_add,sum_add_distrib]
  exact (add_right_comm _ _ _).trans (add_assoc _ _ _)

def check (d : Data) (i x y : ℕ) :=
  let l := (K*ones 400 + S*d.row i) + d.act y
  let r := d.act x
  ok 400 40 x && ok 400 40 y &&
    Nat.ble (((x+y) % (R-1))*100000) (276899*S) &&
    Nat.ble r l && ok 400 49 (l-r)

theorem parse (h : d.check i x y = true) :
    power x 400 ∧ power y 400 ∧ (x+y) % (R-1)*100000 ≤ 276899*S ∧
    ∃ z, K*ones 400 + S*d.row i + d.act y = d.act x + z ∧ ∀ j < 400, digit z j < 2*K := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  have L := Nat.le_of_ble_eq_true h.1.2
  have T := (checked h.2 (by decide +kernel)).2
  exact ⟨ok_power h.1.1.1.1,ok_power h.1.1.1.2,
    Nat.le_of_ble_eq_true h.1.1.2,_,(Nat.add_sub_of_le L).symm,T⟩

theorem error (h : d.valid = true) (a : d.check i x y = true)
    (j : ℕ) (u : j < 400) :
    ∃ w ≤ 2*K, K + S*d.digitM i j + d.action y j = d.action x j + w := by
  obtain ⟨p,q,_,z,l,m⟩ := parse a
  have g : Reads z (digit z) (2*K) := fun j v ↦ ⟨rfl,(m j v).le⟩
  have b := (read_row h i).scale (c:=S) (by decide +kernel)
  have c := (uniform (by decide +kernel : K < R)).add b (by decide +kernel)
  have A := (c.add (read_act h q) (by decide +kernel) j u).1
  have B := ((read_act h p).add g (by decide +kernel) j u).1
  rw [l] at A
  exact ⟨_,(m j u).le,A.symm.trans B⟩

end Data

end Ruler170.Lanes
#print axioms Ruler170.Lanes.Data.error
