module

public import Ruler170.RawLines

/-! Piezas activas lejos de los nudos de medida nula. -/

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

def HoldsAt (x : ℝ) : ℕ → Prop
  | 0 => x < b₀
  | 1 => b₀ < x ∧ x < 2*b₀
  | 2 => 2*b₀ < x ∧ x < 1-b₀
  | 3 => 1-b₀ < x ∧ x < 1
  | _ => 1 < x

def contain (l r : ℕ) (u v : Line) : ℕ → Bool
  | 0 => v.before (.fixed knot) l r
  | 1 => (Line.fixed knot).before u l r && v.before (.fixed (2*knot)) l r
  | 2 => (Line.fixed (2*knot)).before u l r && v.before (.fixed (B-knot)) l r
  | 3 => (Line.fixed (B-knot)).before u l r && v.before (.fixed B) l r
  | _ => (Line.fixed B).before u l r

variable {l r i : ℕ} {u v : Line} {t x : ℝ}

theorem contained (e : contain l r u v i = true)
    (ht : t ∈ Icc (site l) (site r)) (hx : x ∈ Ioo (u.value t) (v.value t)) : HoldsAt x i := by
  have P (j : ℕ) (a : (Line.fixed j).before u l r = true) : edge j < x :=
    (Line.fixed_eq j t) ▸ ((Line.ordered _ _ a ht).trans_lt hx.1)
  have Q (j : ℕ) (a : v.before (.fixed j) l r = true) : x < edge j :=
    (Line.fixed_eq j t) ▸ hx.2.trans_le (Line.ordered _ _ a ht)
  have j : edge (2*knot) = 2*b₀ := by norm_num [edge,B,knot,b₀]
  have k : edge (B-knot) = 1-b₀ := by norm_num [edge,B,knot,b₀]
  match i with
  | 0 => simpa only [knot_eq,HoldsAt] using Q knot e
  | 1 =>
    rw [contain,Bool.and_eq_true] at e
    simpa only [knot_eq,j,HoldsAt] using And.intro (P _ e.1) (Q _ e.2)
  | 2 =>
    rw [contain,Bool.and_eq_true] at e
    simpa only [j,k,HoldsAt] using And.intro (P _ e.1) (Q _ e.2)
  | 3 =>
    rw [contain,Bool.and_eq_true] at e
    simpa only [k,edge_end,HoldsAt] using And.intro (P _ e.1) (Q _ e.2)
  | n+4 => simpa only [edge_end,HoldsAt] using P B e

theorem piece_eval (e : HoldsAt x i) (s : Shape) (d : Triple) :
    s.val x = ev (s.piece i) x ∧ d.val x = ev (d.piece i) x := by
  have p : b₀ < 2*b₀ := by norm_num [b₀]
  have q : 2*b₀ < 1-b₀ := by norm_num [b₀]
  have r : 1-b₀ < 1 := by norm_num [b₀]
  rw [Shape.val,Triple.expand]
  match i with
  | 0 =>
    rw [HoldsAt] at e
    simp [e,e.le.not_gt,(e.trans p).le.not_gt,((e.trans p).trans q).le.not_gt,
      mem_Ioo,indicator,Shape.piece,Triple.piece,ev,Enclose.eval]
  | 1 =>
    rw [HoldsAt] at e
    simp [e.1,e.1.le.not_gt,e.2,e.2.le.not_gt,(e.2.trans q).le.not_gt,mem_Ioo,indicator,
      Shape.piece,Triple.piece]
  | 2 =>
    rw [HoldsAt] at e
    simp [e.1,e.1.le.not_gt,(p.trans e.1).le.not_gt,e.2,e.2.le.not_gt,mem_Ioo,indicator,
      Shape.piece,Triple.piece]
  | 3 =>
    rw [HoldsAt] at e
    simp [e.1,e.1.le.not_gt,(q.trans e.1).le.not_gt,((p.trans q).trans e.1).le.not_gt,
      e.2,mem_Ioo,indicator,Shape.piece,Triple.piece]
  | n+4 =>
    change 1 < x at e
    simp [e.le.not_gt,(r.trans e).le.not_gt,(q.trans (r.trans e)).le.not_gt,(p.trans (q.trans (r.trans e))).le.not_gt,
      mem_Ioo,indicator,Shape.piece,Triple.piece,ev,Enclose.eval]

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.contained
#check @RawPrice.piece_eval
#print axioms RawPrice.contained
#print axioms RawPrice.piece_eval
