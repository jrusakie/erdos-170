module

public import Ruler170.TapNode

/-! Tres divisiones con signo para la lectura completa de un tap cúbico. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

theorem pitch_eq : (pitch:ℝ)/span = dx := by
  norm_num [pitch,span,knot,B,dx,b₀]

theorem pitch_pos : (0:ℝ) < pitch := by norm_num [pitch,knot,B]

theorem next_site (j : ℤ) : site (j+pitch) = site j + dx := by
  rw [site,Int.cast_add,add_div,pitch_eq,site]

theorem prev_site (j : ℤ) : site (j-pitch) = site j - dx := by
  rw [site,Int.cast_sub,sub_div,pitch_eq,site]

def combine (c u y : ℝ) := c*(dx + dx^3/3) + u/dx - 4*y*dx

def parts (c u y : ℤ) :=
  c*pitch*(3*span^2+pitch^2)/(3*span^3) + u*span/pitch - 4*y*pitch/span

theorem parts_cost (c u y : ℤ) :
    |(parts c u y:ℝ) - combine c u y| ≤ 3 := by
  have E := span_pos
  have G := pitch_pos
  have T : (0:ℝ) < ((3*span^3:ℤ):ℝ) := by push_cast; positivity
  have L := Jets.floor_cost (c*pitch*(3*span^2+pitch^2)) _ T
  have M := Jets.floor_cost (u*span) _ G
  have R := Jets.floor_cost (4*y*pitch) _ E
  have eq : ((c*pitch*(3*span^2+pitch^2):ℤ):ℝ) / ((3*span^3:ℤ):ℝ) =
      c*(dx + dx^3/3) := by
    rw [← pitch_eq]
    push_cast
    field_simp
  rw [eq] at L
  rw [Int.cast_mul,← div_div_eq_mul_div, pitch_eq] at M
  rw [Int.cast_mul,mul_div_assoc,pitch_eq,Int.cast_mul,Int.cast_ofNat] at R
  rw [parts,Int.cast_sub,Int.cast_add,combine,abs_le]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp M,abs_le.mp R]

theorem combine_cost {c u y d v z : ℝ} (C : |c-d| ≤ 1) (U : |u-v| ≤ 1280)
    (Y : |y-z| ≤ 64) : |combine c u y - combine d v z| ≤ 1999997 := by
  have E := dx_pos
  have F : dx ≤ 1 := Band.mesh_upper.trans (by norm_num)
  have G : dx + dx^3/3 ≤ 2 := by
    linarith only [F,pow_le_pow_left₀ E.le F 3]
  have L : |(c-d)*(dx+dx^3/3)| ≤ 1*2 := by
    rw [abs_mul,abs_of_pos (show 0 < dx + dx^3/3 by positivity)]
    exact mul_le_mul C G (by positivity) zero_le_one
  have M : |(u-v)/dx| ≤ 1920000 := by
    rw [abs_div,abs_of_pos E,div_le_iff₀ E]
    exact U.trans (by norm_num [dx,b₀])
  have R : |(y-z)*dx| ≤ 64*1 := by
    rw [abs_mul,abs_of_pos E]
    exact mul_le_mul Y F E.le (by norm_num)
  rw [show combine c u y - combine d v z =
    (c-d)*(dx+dx^3/3)+(u-v)/dx-4*((y-z)*dx) by unfold combine; ring,abs_le]
  constructor <;> linarith only [abs_le.mp L,abs_le.mp M,abs_le.mp R]

def Node.sum (n : Node) := n.two + 4*n.four

theorem Near.sum {N : Node} {P : ℝ → Tower ℝ} {x : ℝ} (e : Near N (P x)) :
    |(N.sum:ℝ) - scale * delta P x| ≤ 320 := by
  rw [Node.sum,delta,Int.cast_add,Int.cast_mul,Int.cast_ofNat,abs_le]
  constructor <;> linarith only [abs_le.mp e.two,abs_le.mp e.four]

def triple (C : ℤ) (l m r : Node) := parts C (l.sum - 2*m.sum + r.sum) m.two

theorem triple_cost {T : Table} {c x : ℝ} {C : ℤ} {l m r : Node}
    (a : |(C:ℝ) - scale*c| ≤ 1) (L : Near l (tower T (x-dx))) (M : Near m (tower T x))
    (R : Near r (tower T (x+dx))) :
    |(triple C l m r:ℝ) - scale*sample T c x| ≤ 2000000 := by
  let u := l.sum - 2*m.sum + r.sum
  let v := delta (tower T) (x-dx) - 2*delta (tower T) x + delta (tower T) (x+dx)
  have V : |(u:ℝ) - scale*v| ≤ 1280 := by
    simp only [u,v,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,abs_le]
    constructor <;> linarith only [abs_le.mp L.sum,abs_le.mp M.sum,abs_le.mp R.sum]
  have H := combine_cost a V M.two
  have Q : scale*sample T c x =
      combine (scale*c) (scale*v) (scale*(tower T x).two) := by
    unfold sample evaluate combine v
    rw [sub_div,show 4*dx^2*(tower T x).two/dx = 4*dx*(tower T x).two by
      have := dx_pos; field_simp]
    ring
  rw [Q]
  exact (abs_sub_le _ (combine C u m.two) _).trans
    ((add_le_add (parts_cost C u m.two) H).trans (by norm_num))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.parts_cost
#check @Cubic.combine_cost
#check @Cubic.triple_cost
#print axioms Cubic.parts_cost
#print axioms Cubic.combine_cost
#print axioms Cubic.triple_cost
