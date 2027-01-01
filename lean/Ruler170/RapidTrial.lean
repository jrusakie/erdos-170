module

public import Ruler170.RapidWindow

/-! Ensayos de cualquier precisión. La ecuación adjunta tiene una suma y una diferencia de argumentos. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

open Ruler170.Stationary

structure Offer where
  grid : Grid
  g : Chart
  q : Chart
  u : ℚ
  depth : ℕ

namespace Offer

def one : Chart := Chart.const 0 [1]

def weigh (u : ℚ) (g : Chart) := g.scale u.num u.den u.den_pos

variable (p : Offer)

def first := ((weigh p.u p.g).plus (p.grid.cross p.g p.g)).sub one

def second := ((weigh p.u p.q).plus
  ((p.grid.star p.q p.g).plus (p.grid.cross p.q p.g))).sub one

def dot (b : Grid) (q f : Chart) := (b.pair (b.reverse q) f).sample 0

def massQ := p.u + dot p.grid p.g one - dot p.grid p.q p.first

noncomputable def G := p.grid.inside p.g
noncomputable def Q := p.grid.inside p.q

def fitsBox (e : ℚ) : Bool :=
  decide (0.160103 ≤ p.grid.front ∧ p.grid.front ≤ 0.160297 ∧
    |p.u-0.6266| ≤ 0.001 ∧ |p.g.sample p.grid.s| ≤ e) &&
  p.grid.window p.g p.depth (1602*p.grid.d/10000) (8398*p.grid.d/10000) &&
  p.g.bounded p.depth p.grid.s p.grid.d 2 &&
  p.q.bounded p.depth p.grid.s p.grid.d 1.4

def accept (e : ℚ) : Bool :=
  p.fitsBox e && decide (|1-dot p.grid p.q p.g| ≤ e) &&
  p.first.bounded p.depth p.grid.s p.grid.d e &&
  p.second.bounded p.depth p.grid.s p.grid.d e

theorem weigh_val (u : ℚ) (g : Chart) (x : ℝ) :
    (weigh u g).val x = (u:ℝ)*g.val x := by
  rw [weigh,Chart.scale_val,Rat.cast_def]

theorem one_val (b : Grid) {x : ℝ} (a : 0 ≤ x) : b.value one x = 1 := by
  simpa only [Int.cast_one,Grid.value,one] using Chart.scalar 0 1 (x:=b.d*x)
    (by rw [Int.cast_zero]; exact mul_nonneg b.pos.le a)

variable {p} (A : (p.grid.front:ℝ) ∈ axis)
include A

theorem in_range : p.grid.front ≤ 1 := by
  have H := (axis_bounds A).2
  exact_mod_cast (show (p.grid.front:ℝ) ≤ 1 by linarith)

theorem edge_val : p.G p.grid.front = (p.g.sample p.grid.s:ℝ) := by
  have H := (axis_bounds A).2
  rw [G,p.grid.on_grid p.g (show (p.grid.front:ℝ) ∈ Icc (p.grid.front:ℝ) 1 from
    ⟨le_rfl,by linarith⟩),p.grid.knot,Chart.sample_ok]

theorem primary {x : ℝ} (hx : x ∈ Icc (p.grid.front:ℝ) 1) :
    p.grid.value p.first x = (p.u:ℝ)*p.G x + phi p.G x - 1 := by
  have H := Grid.cross_val (in_range A) p.g p.g x
  have P := one_val p.grid ((axis_pos A).le.trans hx.1)
  simp only [first,Grid.value,Chart.sub_val,Chart.plus_val,weigh_val,G,Grid.on_grid _ _ hx]
  rw [show (p.grid.cross p.g p.g).val (p.grid.d*x) = phi p.G x from H,
    show one.val (p.grid.d*x) = 1 from P]
  rfl

theorem transpose {x : ℝ} (hx : x ∈ Icc (p.grid.front:ℝ) 1)
    (g : Piece p.grid.front p.G) (q : Piece p.grid.front p.Q) :
    p.grid.value p.second x = adj p.u p.G p.Q x - 1 := by
  have H := Grid.cross_val (in_range A) p.q p.g x
  have T := Grid.star_val (in_range A) p.q p.g x
  have P := one_val p.grid ((axis_pos A).le.trans hx.1)
  have J : Integrable (fun y ↦ p.Q y * p.G (x+y)) := by
    simpa only [add_comm _ x] using q.product g.integrable x
  have I : Integrable (fun y ↦ p.Q y * p.G (x-y)) := by
    obtain ⟨k,_,b⟩ := g.bound
    exact q.integrable.mul_bdd (c:=k)
      ((g.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ b _)
  rw [Grid.value,second,Chart.sub_val,Chart.plus_val,Chart.plus_val,weigh_val,
    show (p.grid.cross p.q p.g).val (p.grid.d*x) = corr p.Q p.G x from H,
    show (p.grid.star p.q p.g).val (p.grid.d*x) = ∫ y, p.Q y * p.G (x-y) from T,
    show one.val (p.grid.d*x) = 1 from P,← p.grid.on_grid p.q hx,adj,Stationary.symm,corr]
  simp only [mul_add,integral_add I J,add_comm _ x]
  rfl

theorem dot_val (f : Chart) :
    (dot p.grid p.q f:ℝ) = ∫ x, p.Q x * p.grid.value f x :=
  Grid.read_zero (in_range A) p.q f

theorem moment : (dot p.grid p.q p.g:ℝ) = ∫ x, p.Q x * p.G x := by
  rw [dot_val A]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Icc (p.grid.front:ℝ) 1
  · rw [G,Grid.on_grid _ _ h]
    rfl
  rw [Q,Grid.inside,indicator_of_notMem h,zero_mul,zero_mul]

theorem price : (p.massQ:ℝ) = corrected p.u p.G p.Q := by
  have l : (dot p.grid p.g one:ℝ) = ∫ x, p.G x := by
    rw [dot,Grid.read_zero (in_range A)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ Icc (p.grid.front:ℝ) 1
    · rw [one_val _ ((axis_pos A).le.trans h.1),mul_one]
      rfl
    simp only [G,Grid.inside,indicator_of_notMem h,zero_mul]
  rw [massQ,Rat.cast_sub,Rat.cast_add,l,dot_val A,corrected,Stationary.mass]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [slackD]
  by_cases h : x ∈ Icc (p.grid.front:ℝ) 1
  · rw [primary A h]
  rw [Q,Grid.inside,indicator_of_notMem h,zero_mul,zero_mul]

end Offer

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Offer.transpose
#print axioms Ruler170.Rapid.Offer.price
