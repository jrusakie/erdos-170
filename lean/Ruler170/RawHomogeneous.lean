module

public import Ruler170.RawBundle

/-! Signo en un intervalo cerrado por sustitución homogénea con parámetro no negativo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

def twice : ℕ := 2*B

def site (j : ℕ) := (j:ℝ) / twice

theorem twice_pos : (0:ℝ) < twice := by norm_num [twice,B]

theorem site_le {i j : ℕ} : site i ≤ site j ↔ i ≤ j := by
  rw [site,site,div_le_div_iff_of_pos_right twice_pos,Nat.cast_le]

def linear (a b : ℕ) (p : Vec) : Vec :=
  Enclose.add (Enclose.mul a p) (0::Enclose.mul b p)

theorem linear_read (a b : ℕ) (p : Vec) (z : ℝ) :
    Enclose.eval (linear a b p) z = (a + (b:ℝ)*z)*Enclose.eval p z := by
  rw [linear,Enclose.eval_add,Enclose.eval_mul,Enclose.eval,Enclose.eval_mul]
  push_cast
  ring

def transform (l r : ℕ) : Vec → Vec × Vec
  | [] => ([1],[])
  | a::p =>
    let t := transform l r p
    let d := linear twice twice t.1
    (d,Enclose.add (Enclose.mul a d) (linear l r t.2))

theorem transform_eq {l r : ℕ} {t z : ℝ} (h : 0 ≤ z)
    (e : (l:ℝ) + r*z = (twice + (twice:ℝ)*z)*t) (p : Vec) :
    let a := transform l r p
    0 < Enclose.eval a.1 z ∧ Enclose.eval a.2 z = Enclose.eval a.1 z * Enclose.eval p t := by
  induction p with
  | nil => norm_num [transform,Enclose.eval]
  | cons a p ih =>
    obtain ⟨P,Q⟩ := ih
    simp only [transform,linear_read,Enclose.eval_add,Enclose.eval_mul,Q,e,Enclose.eval]
    exact ⟨mul_pos (add_pos_of_pos_of_nonneg twice_pos (mul_nonneg twice_pos.le h)) P,by ring⟩

def good (p : Vec) := p.all (fun a ↦ decide (0 ≤ a))

theorem good_eval {p : Vec} (e : good p = true) {z : ℝ} (h : 0 ≤ z) :
    0 ≤ Enclose.eval p z := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    have H : 0 ≤ a ∧ good p = true := by simpa [good] using e
    rw [Enclose.eval]
    exact add_nonneg (by exact_mod_cast H.1) (mul_nonneg h (ih H.2))

theorem transformed {l r : ℕ} {p : Vec} (lt : l < r)
    (e : good (transform l r p).2 = true) {t : ℝ} (h : t ∈ Icc (site l) (site r)) :
    0 ≤ Enclose.eval p t := by
  have P : site l < site r := lt_of_not_ge (fun v ↦ lt.not_ge (site_le.mp v))
  have C : IsClosed {z : ℝ | 0 ≤ Enclose.eval p z} := isClosed_le continuous_const (poly_cont p)
  apply (show Icc (site l) (site r) ⊆ {z : ℝ | 0 ≤ Enclose.eval p z} from ?_) h
  rw [← closure_Ico P.ne]
  refine closure_minimal ?_ C
  intro u hu
  have m := (div_le_iff₀ twice_pos).mp hu.1
  have n := (lt_div_iff₀ twice_pos).mp hu.2
  let z := (u * twice - l) / (r - u * twice : ℝ)
  have Z : 0 ≤ z := div_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n.le)
  have E : (l:ℝ) + r*z = (twice + (twice:ℝ)*z)*u := by
    have H : z * (r-u*twice) = u*twice-l := div_mul_cancel₀ _ (sub_pos.mpr n).ne'
    linarith only [H]
  obtain ⟨a,b⟩ := transform_eq Z E p
  exact nonneg_of_mul_nonneg_right (b ▸ good_eval e Z : 0 ≤ _ * Enclose.eval p u) a

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.transform_eq
#check @RawPrice.transformed
#print axioms RawPrice.transform_eq
#print axioms RawPrice.transformed
