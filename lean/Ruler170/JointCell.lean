module

public import Ruler170.JointPassage

/-! Teorema fundamental para un panel, incluido el panel final cerrado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Passage
variable (w : Passage) {p : Panel} {y a b : ℝ} {D F : ℝ → ℝ}

theorem cell_int (c : Continuous D) (p : Panel) (a b y : ℝ) :
    IntegrableOn ((w.cell p y).indicator D) (Ioc a b) := by
  have E : Measurable (fun x ↦ w.input x y) := by cases w <;> simp only [input] <;> fun_prop
  have S : MeasurableSet (domain p) := by
    unfold domain hull
    split
    · exact measurableSet_Icc
    exact measurableSet_Ico
  exact ((c.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator (E S)

theorem cell_increment (v : p.valid = true) (c : Continuous D)
    (d : ∀ t, HasDerivAt F (D t) t) (h : a ≤ b)
    (l : ∀ n, a ≠ w.mark n y) (r : ∀ n, b ≠ w.mark n y) :
    (w.cell p y).indicator F b - (w.cell p y).indicator F a =
    (∫ x in Ioc a b, (w.cell p y).indicator D x) +
      (hit a b (w.mark p.l y) * w.speed * F (w.mark p.l y) -
       hit a b (w.mark p.r y) * w.speed * F (w.mark p.r y)) := by
  have I : IntegrableOn D (Ioc a b) := c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have E : (∫ x in Ioc a b, (w.cell p y).indicator D x) =
      (∫ x in Ioc a b, (w.side p.l y).indicator D x) -
      (∫ x in Ioc a b, (w.side p.r y).indicator D x) := by
    rw [← integral_sub (I.indicator (w.side_meas _ _)) (I.indicator (w.side_meas _ _))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (w.mark p.l y)),
      ae_restrict_of_ae (volume.ae_ne (w.mark p.r y))] with x s t
    exact w.cell_eq v D s t
  rw [E,w.cell_eq v F (r _) (r _),w.cell_eq v F (l _) (l _)]
  linarith only [w.side_eq c d h (l p.l) (r p.l),w.side_eq c d h (l p.r) (r p.r)]

def coeff : Passage → ℝ → ℝ → ℝ
  | .plus,x,y => exp (-2*(x+y-2*b₀))
  | .minus,x,y => exp (-2*(x+y-2*b₀))
  | .total,x,y => cosh (2*(x-y))

def rateW : Passage → ℝ → ℝ → ℝ
  | .plus,x,y => -2*exp (-2*(x+y-2*b₀))
  | .minus,x,y => -2*exp (-2*(x+y-2*b₀))
  | .total,x,y => 2*sinh (2*(x-y))

theorem input_D (x y : ℝ) : HasDerivAt (fun t ↦ w.input t y) w.speed x := by
  cases w
  · exact (hasDerivAt_id' x).sub_const y
  · exact (hasDerivAt_id' x).const_sub y
  exact (hasDerivAt_id' x).add_const y

theorem coeff_D (x y : ℝ) : HasDerivAt (fun t ↦ w.coeff t y) (w.rateW x y) x := by
  have h : HasDerivAt (fun t ↦ exp (-2*(t+y-2*b₀))) (-2*exp (-2*(x+y-2*b₀))) x := by
    convert (((((hasDerivAt_id' x).add_const y).sub_const (2*b₀)).const_mul (-2)).exp) using 1
    ring
  cases w
  · exact h
  · exact h
  simp only [coeff,rateW]
  convert ((((hasDerivAt_id' x).sub_const y).const_mul 2).cosh) using 1
  ring

def smooth (d : ℤ) (p : Panel) (y x : ℝ) := poly d p (w.input x y) * w.coeff x y

def flux (d : ℤ) (p : Panel) (y x : ℝ) :=
  rise d p (w.input x y) * w.speed * w.coeff x y + poly d p (w.input x y) * w.rateW x y

theorem smooth_D (d : ℤ) (p : Panel) (y x : ℝ) :
    HasDerivAt (w.smooth d p y) (w.flux d p y x) x :=
  ((poly_D d p _).comp x (w.input_D x y)).mul (w.coeff_D x y)

theorem flux_cont (d : ℤ) (p : Panel) (y : ℝ) : Continuous (w.flux d p y) := by
  have S : Continuous (fun x ↦ w.input x y) := continuous_iff_continuousAt.mpr
    (fun x ↦ (w.input_D x y).continuousAt)
  have C : Continuous (fun x ↦ w.coeff x y) := continuous_iff_continuousAt.mpr
    (fun x ↦ (w.coeff_D x y).continuousAt)
  have R : Continuous (fun x ↦ w.rateW x y) := by cases w <;> simp only [rateW] <;> fun_prop
  exact ((((rise_cont d p).comp S).mul continuous_const).mul C).add (((poly_cont d p).comp S).mul R)

end Passage

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Passage.cell_increment
#check @Passage.smooth_D
#check @Passage.flux_cont
#print axioms Passage.cell_increment
#print axioms Passage.smooth_D
#print axioms Passage.flux_cont
