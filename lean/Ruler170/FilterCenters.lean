module

public import Ruler170.FilterContactCode

/-! Lectura de los momentos centrados y de cuatro precios en escala común. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

namespace Panel
variable (p : Panel)

def T (x : ℝ) := overlap p.F 2 x - x^2*p.K x
def U (x : ℝ) := overlap p.F 4 x - 6*x^2*overlap p.F 2 x + 5*x^4*p.K x

def center (x : ℝ) := p.K x + 0.0121*p.T x
def edge (x : ℝ) := p.K x + 0.0242*p.T x + (0.22^4/24)*p.U x
def weight (x : ℝ) := (16383*area p.F x + area p.F (2*x))/128
def error (x : ℝ) := 0.00000016*x^6*p.weight x
def top (x : ℝ) := (1.3-0.143*(2-2*x)+0.007*(2-2*x)^2)*p.K x

def Tcode := lift2 p.a2-X*X*lift2 p.a0
def Ucode := lift2 p.a4-C 6*(X*X)*lift2 p.a2+C 5*(X*X*(X*X))*lift2 p.a0
def wcode := C 16383*code (0::p.sqr)+lift2 (0::p.sqr)
def middle := C 2400000000*lift2 p.a0+C 29040000*p.Tcode
def side := C 2400000000*lift2 p.a0+C 58080000*p.Tcode+C 234256*p.Ucode
def radiusCode := C 3*(X*X*(X*X)*(X*X))*p.wcode
def ceiling := (C 3120000000-C 343200000*lag+C 16800000*(lag*lag))*lift2 p.a0

def factor := 2400000000*(p.scale:ℝ)

variable (s : p.Sound)
include s

theorem read_T (x : ℝ) : Rep x p.Tcode (p.scale*p.T x) := by
  have E := (rep_lift2 x p.a2).minus (((rep_X x).times (rep_X x)).times (p.read_K s x))
  rw [s.two] at E
  unfold Tcode T
  convert E using 1
  ring

theorem read_U (x : ℝ) : Rep x p.Ucode (p.scale*p.U x) := by
  have Z := (rep_X x).times (rep_X x)
  have E := ((rep_lift2 x p.a4).minus (((rep_C x 6).times Z).times
    (rep_lift2 x p.a2))).plus (((rep_C x 5).times (Z.times Z)).times (p.read_K s x))
  rw [s.two,s.four,Int.cast_ofNat,Int.cast_ofNat] at E
  unfold Ucode U
  convert E using 1
  ring

theorem read_W (x : ℝ) : Rep x p.wcode (128*p.scale*p.weight x) := by
  have E := ((rep_C x 16383).times (rep x (0::p.sqr))).plus (rep_lift2 x (0::p.sqr))
  rw [s.square,s.square,Int.cast_ofNat] at E
  unfold wcode weight
  convert E using 1
  ring

theorem read_middle (x : ℝ) : Rep x p.middle (p.factor*p.center x) := by
  have E := ((rep_C x 2400000000).times (p.read_K s x)).plus
    ((rep_C x 29040000).times (p.read_T s x))
  simp only [Int.cast_ofNat] at E
  unfold middle factor center
  convert E using 1
  ring

theorem read_side (x : ℝ) : Rep x p.side (p.factor*p.edge x) := by
  have E := (((rep_C x 2400000000).times (p.read_K s x)).plus
    ((rep_C x 58080000).times (p.read_T s x))).plus ((rep_C x 234256).times (p.read_U s x))
  simp only [Int.cast_ofNat] at E
  unfold side factor edge
  convert E using 1
  ring

theorem read_radius (x : ℝ) : Rep x p.radiusCode (p.factor*p.error x) := by
  have Z := (rep_X x).times (rep_X x)
  have E := ((rep_C x 3).times ((Z.times Z).times Z)).times (p.read_W s x)
  simp only [Int.cast_ofNat] at E
  unfold radiusCode factor error
  convert E using 1
  ring

theorem read_ceiling (x : ℝ) : Rep x p.ceiling (p.factor*p.top x) := by
  have Z := rep_lag x
  have E := (((rep_C x 3120000000).minus ((rep_C x 343200000).times Z)).plus
    ((rep_C x 16800000).times (Z.times Z))).times (p.read_K s x)
  simp only [Int.cast_ofNat] at E
  unfold ceiling factor top
  convert E using 1
  ring

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.read_T
#check @Ruler170.FinitePoly.Panel.read_U
#check @Ruler170.FinitePoly.Panel.read_W
#check @Ruler170.FinitePoly.Panel.read_middle
#check @Ruler170.FinitePoly.Panel.read_side
#check @Ruler170.FinitePoly.Panel.read_radius
#check @Ruler170.FinitePoly.Panel.read_ceiling
#print axioms Ruler170.FinitePoly.Panel.read_T
#print axioms Ruler170.FinitePoly.Panel.read_U
#print axioms Ruler170.FinitePoly.Panel.read_W
#print axioms Ruler170.FinitePoly.Panel.read_middle
#print axioms Ruler170.FinitePoly.Panel.read_side
#print axioms Ruler170.FinitePoly.Panel.read_radius
#print axioms Ruler170.FinitePoly.Panel.read_ceiling
