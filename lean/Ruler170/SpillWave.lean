module

public import Ruler170.SpillExpGrid

/-! La prueba third se controla por un único perfil de distancia, con salto en b. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Enclose Exact.Short Stationary Stationary.Solution

def wave (u : Front) : Test := Borel.fixed (1/u.m) - u.W + u.β • u.Y

theorem wave_apply (u : Front) (z : ℝ) :
    (wave u).val z = 1/u.m - u.W.val z + u.β*u.Y.val z := by rw [wave,add_val,sub_val,scale_val,fixed_val]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem third_eq {t x : ℝ} (e : |t-x| ≤ 1) :
    (u.third t).val x = (wave u).val |t-x| := by
  have B := (begin_bound d).1
  have Y := y_bounds d
  have W : u.W.val (t-x) = u.W.val |t-x| := by
    obtain ⟨w,S⟩ := d.stationary
    rw [exactSource_eq A Z S d.variation] at d
    rw [d.first]
    exact (S.extension_agrees _ e).trans (S.extension_on (abs_nonneg _) e).symm
  rw [Front.third,add_val,sub_val,scale_val,add_val,mirrorAt_apply,mirrorAt_apply,wave_apply,W]
  change 1/u.m - u.W.val |t-x| + u.β*(u.Y.val (x-t)+u.Y.val (t-x)) = _
  rcases le_total x t with lt|lt
  · rw [abs_of_nonneg (sub_nonneg.mpr lt),Y.left (x-t) (by linarith only [B,lt]),zero_add]
  rw [abs_of_nonpos (sub_nonpos.mpr lt),neg_sub,Y.left (t-x) (by linarith only [B,lt]),add_zero]

theorem wave_on {x c : ℝ} (e : x ∈ Icc u.b 1)
    (l : 0.685-c ≤ dual.val (max b₀ x)) (h : dual.val (max b₀ x) ≤ 0.596+c) :
    |(wave u).val x| ≤ c := by
  have Y := mul_le_mul (beta_cap d) ((y_bounds d).size x e) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at Y
  obtain ⟨w,S⟩ := d.stationary
  have r : |1/u.m - 1/centre| ≤ 3.07e-43 := S.mass_reciprocal
  unfold centre at r
  have i : 0 ≤ x := by linarith only [(begin_bound d).1,e.1]
  rw [wave_apply]
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  change |1/u.m - S.extension.val x + u.β*u.Y.val x| ≤ c
  rw [S.extension_on i e.2]
  have E := S.w_close x e
  rw [abs_le]
  constructor <;> linarith only [l,h,abs_le.mp E,abs_le.mp r,abs_le.mp Y]

theorem wave_box {l h : ℕ} {a b : ℤ} {n : ℕ} {x c : ℝ}
    (j : dual.check l h ⟨a,b⟩ n = true) (t : x ∈ Icc (edge l) (edge h))
    (i : x ∈ Icc (0.2:ℝ) 1) (r : 0.685-c ≤ a/1000000) (s : (b:ℝ)/1000000 ≤ 0.596+c) :
    |(wave u).val x| ≤ c := by
  have e : x ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) i.1,i.2⟩
  have E := from_box (Data.cert dual_ok j x e t)
  apply wave_on d ⟨by linarith only [(begin_bound d).2,i.1],i.2⟩ <;> rw [max_eq_right e.1]
  · exact r.trans E.1
  exact E.2.trans s

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.third_eq
#check @Wide.wave_on
#check @Wide.wave_box
#print axioms Wide.third_eq
#print axioms Wide.wave_on
#print axioms Wide.wave_box
