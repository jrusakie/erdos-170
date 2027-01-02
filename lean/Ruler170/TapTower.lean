module

public import Ruler170.TapIntegral

/-! Cuatro primitivas con valores iniciales independientes en cada carta. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def grow (p : Panel) (e : Tower ℤ) : Tower (List ℤ) :=
  let a := integrate p e.one p.z
  let b := integrate p e.two a
  let c := integrate p e.three b
  ⟨a,b,c,integrate p e.four c⟩

def finish (t : Tower (List ℤ)) : Tower ℤ :=
  ⟨t.one.sum,t.two.sum,t.three.sum,t.four.sum⟩

def state (d : ℤ) (e : Tower ℤ) : Tower ℝ :=
  let a := nextDen d
  let b := nextDen a
  let c := nextDen b
  ⟨e.one/(a:ℝ),e.two/(b:ℝ),e.three/(c:ℝ),e.four/(nextDen c:ℝ)⟩

def chart (d : ℤ) (p : Panel) (t : Tower (List ℤ)) (x : ℝ) : Tower ℝ :=
  let a := nextDen d
  let b := nextDen a
  let c := nextDen b
  ⟨readPoly a p t.one x,readPoly b p t.two x,readPoly c p t.three x,
    readPoly (nextDen c) p t.four x⟩

variable {p : Panel}

theorem chart_smooth (v : p.valid = true) (d : ℤ) (e : Tower ℤ) :
    Smooth (poly d p) (chart d p (grow p e)) := by
  have n : p.z.length ≤ 28 := (of_decide_eq_true v).2
  refine ⟨poly_cont d p,integral_D v d e.one p.z (by omega),?_,?_,?_⟩
  · exact integral_D v (nextDen d) e.two (grow p e).one (by
      simp only [grow,integrate_len]; omega)
  · exact integral_D v (nextDen (nextDen d)) e.three (grow p e).two (by
      simp only [grow,integrate_len]; omega)
  · exact integral_D v (nextDen (nextDen (nextDen d))) e.four (grow p e).three (by
      simp only [grow,integrate_len]; omega)

theorem left_integral (p : Panel) (e : ℤ) (z : List ℤ) :
    leftValue (integrate p e z) = e := by
  simp only [integrate,leftValue,add_sub_cancel_right]

theorem chart_left (v : p.valid = true) (d : ℤ) (e : Tower ℤ) :
    chart d p (grow p e) (Enclose.edge p.l) = state d e := by
  have a : arg p (Enclose.edge p.l) = -1 := by
    have H := base_pos
    have F := extent_pos v
    rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at F
    rw [arg,Enclose.edge]; field_simp; ring
  simp only [chart,grow,state,readPoly,a,left_eval,left_integral]

theorem chart_right (v : p.valid = true) (d : ℤ) (t : Tower (List ℤ)) :
    chart d p t (Enclose.edge p.r) = state d (finish t) := by
  have a : arg p (Enclose.edge p.r) = 1 := by
    have H := base_pos
    have F := extent_pos v
    rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at F
    rw [arg,Enclose.edge]; field_simp; ring
  simp only [chart,state,finish,readPoly,a,right_eval]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.chart_smooth
#check @Cubic.chart_left
#check @Cubic.chart_right
#print axioms Cubic.chart_smooth
#print axioms Cubic.chart_left
#print axioms Cubic.chart_right
