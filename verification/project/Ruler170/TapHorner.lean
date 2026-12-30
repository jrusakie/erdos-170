module

public import Ruler170.TapScale
public import Ruler170.JetRound

/-! Redondeo de cada coeficiente y de cada paso del esquema de Horner. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def scale : ℤ := 10^26

def lower (d : ℤ) (z : List ℤ) : List ℤ := z.map (fun k ↦ scale*k/d)

def hor (x y : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::z => a + x*hor x y z/y

theorem floor_mul {d : ℤ} (h : (0:ℝ) < d) (x y : ℤ) :
    |((x*y/d:ℤ):ℝ) - (x:ℝ)/d*y| ≤ 1 := by
  rw [div_mul_eq_mul_div,← Int.cast_mul]
  exact Jets.floor_cost _ _ h

theorem lower_cost {d : ℤ} (h : (0:ℝ) < d) (c : ℤ) :
    |((scale*c/d:ℤ):ℝ) - (scale:ℝ)*(c/d:ℝ)| ≤ 1 := by
  rw [← mul_div_assoc,← Int.cast_mul]
  exact Jets.floor_cost _ _ h

theorem hor_cost {x y d : ℤ} (Y : (0:ℝ) < y) (D : (0:ℝ) < d)
    (u : |(x:ℝ)/y| ≤ 1) (z : List ℤ) :
    |(hor x y (lower d z):ℝ) - (scale:ℝ)*(eval z ((x:ℝ)/y)/d)| ≤ 2*z.length := by
  induction z with
  | nil => simp [hor,lower,eval]
  | cons c z ih =>
    let k := hor x y (lower d z)
    let t := (x:ℝ)/y
    have H : |t * ((k:ℝ) - (scale:ℝ)*(eval z t/d))| ≤ 2*z.length := by
      rw [abs_mul]
      exact (mul_le_mul u ih (abs_nonneg _) zero_le_one).trans (one_mul _).le
    rw [show lower d (c::z) = (scale*c/d:ℤ)::lower d z by rfl,hor,Int.cast_add,eval,
      List.length_cons,Nat.cast_succ]
    have E := abs_le.mp (floor_mul Y x k)
    have F := abs_le.mp (lower_cost D c)
    have G := abs_le.mp H
    change |((scale*c/d:ℤ):ℝ) + ((x*k/y:ℤ):ℝ) -
      (scale:ℝ)*(((c:ℝ)+t*eval z t)/d)| ≤ 2*((z.length:ℝ)+1)
    rw [abs_le]
    constructor
    · linear_combination E.1 + F.1 + G.1
    · linear_combination E.2 + F.2 + G.2

def pitch := (B:ℤ) - knot
def span := 1252 * (B:ℤ)
def site (j : ℤ) := (j:ℝ) / span
def place (n : ℕ) := 1252 * (n:ℤ)
def numer (p : Panel) (j : ℤ) := 2*j - (place p.l + place p.r)
def denom (p : Panel) := place p.r - place p.l

theorem span_pos : (0:ℝ) < span := by
  have H := base_pos
  rw [span,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  positivity

theorem place_eq (n : ℕ) : site (place n) = Enclose.edge n := by
  simp only [site,place,span,Enclose.edge,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  have H := base_pos
  field_simp

theorem site_lt {i j : ℤ} : site i < site j ↔ i < j := by
  rw [site,site,div_lt_div_iff_of_pos_right span_pos,Int.cast_lt]

theorem site_le {i j : ℤ} : site i ≤ site j ↔ i ≤ j := by
  rw [site,site,div_le_div_iff_of_pos_right span_pos,Int.cast_le]

theorem denom_pos {p : Panel} (v : p.valid = true) : (0:ℝ) < denom p := by
  have F := extent_pos v
  rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at F
  simp only [denom,place,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  linarith only [F]

theorem numer_eq (p : Panel) (j : ℤ) :
    (numer p j:ℝ) / denom p = arg p (site j) := by
  have H := base_pos
  simp only [numer,denom,place,arg,site,span,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat]
  rw [show 1252*(p.r:ℝ)-1252*p.l = 1252*((p.r:ℝ)-p.l) by ring,div_mul_eq_div_div]
  congr 1
  field_simp

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hor_cost
#check @Cubic.place_eq
#check @Cubic.numer_eq
#print axioms Cubic.hor_cost
#print axioms Cubic.place_eq
#print axioms Cubic.numer_eq
