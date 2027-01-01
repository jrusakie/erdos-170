module

public import Ruler170.GapProvision

/-! Mayorante cuadrático de la adjunta desde el primer nudo hasta 0,3202. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

namespace RightMajorant

def bound (w : ℝ) := 0.161929 + 2.01*w + 5.2*w^2

def denom : ℤ := 1000000 * (2*(B:ℤ))^2

def quad (l r : ℤ) : List ℤ :=
  let v : ℤ := 2*B
  [161929*v^2 + 2010000*v*l + 5200000*l^2,
   2010000*v*r + 10400000*l*r, 5200000*r^2]

theorem quad_eval (l r : ℤ) (x : ℝ) :
    eval (quad l r) x = (denom:ℝ) * bound ((l+x*r)/(2*(B:ℝ))) := by
  simp only [quad,eval,denom,bound,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat]
  have h := base_pos
  field_simp
  ring

def errorRow (u : Panel) :=
  Enclose.add (Enclose.mul D (quad ((u.l:ℤ)+u.r-2*knot) ((u.r:ℤ)-u.l)))
    (Enclose.mul (-denom) (Exact.Short.scaled u.z))

theorem error_eq (u : Panel) (h : u.valid = true) (x : ℝ) :
    eval (errorRow u) (arg u x) / (((D:ℤ)*denom:ℤ):ℝ) =
    bound (x-b₀) - height u x := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast Enclose.valid u h)
  have T : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  have G := base_pos
  have F : 0 < (denom:ℝ) := by exact_mod_cast (show 0 < denom by decide +kernel)
  rw [errorRow,eval_add,eval_mul,eval_mul,quad_eval,height,← knot_eq,edge,Int.cast_mul]
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_neg]
  have E : (((u.l:ℝ)+u.r-2*knot) + arg u x*((u.r:ℝ)-u.l))/(2*(B:ℝ)) =
      x-(knot:ℝ)/B := by
    rw [arg,div_mul_cancel₀ _ P.ne']
    field_simp
    ring
  rw [E]
  field_simp
  ring

def check (n : ℕ) :=
  dual.rows.all (fun u ↦ inspect u knot (3202*10^41) (errorRow u)
    ((D:ℤ)*denom) ⟨0,2000000⟩ n)

theorem cert {n : ℕ} (a : check n = true) {x : ℝ} (f : x ∈ Icc b₀ 0.3202) :
    dual.val x ≤ bound (x-b₀) := by
  have ok := Data.ok dual_ok
  obtain ⟨u,h,i,e⟩ := Chain.present ok (show x ∈ Icc b₀ 1 from ⟨f.1,f.2.trans (by norm_num)⟩)
  have p := (Chain.inside ok h).2.1
  have pos : 0 < (((D:ℤ)*denom:ℤ):ℝ) := by
    exact_mod_cast (show 0 < (D:ℤ)*denom by decide +kernel)
  have g : x ∈ Icc (edge knot) (edge (3202*10^41)) := by
    rwa [knot_eq,show edge (3202*10^41) = 0.3202 by norm_num [edge,B]]
  have E := inspect_ok p i g pos (List.all_eq_true.mp a u h)
  rw [error_eq u p] at E
  have L := (from_box E).1
  change (Exact.Short.curve dual.rows).val x / ((1:ℕ):ℝ) ≤ _
  rw [e,Nat.cast_one,div_one]
  norm_num at L
  linarith only [L]

end RightMajorant

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RightMajorant.cert
#check @RightMajorant.error_eq
#print axioms RightMajorant.cert
#print axioms RightMajorant.error_eq
