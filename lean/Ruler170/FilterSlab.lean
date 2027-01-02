module

public import Ruler170.FilterRates

/-! Datos comunes de una franja de varianzas. Sólo el signo y la fuga ven la escala móvil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




structure Slab (p : Pair) (w D R m : ℝ) : Prop where
  shape : ∀ i, Support w (p i)
  norm : squareMass p = 1
  support : 0 ≤ w
  width : w*R ≤ 0.055
  scale : 0 < D
  spread : D^2*dispersion p ≤ m*0.95
  moment : D^2*R^2*fourth p ≤ 0.008*0.95
  rate : Rates p R
  law : ∃ C E M, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ M ∧ kernel p 0 0 ≤ M ∧ LocalContact p w C E ∧
    (C*0.95^2 + E*0.95*1.38*D)*R ≤ 0.000041*D^4 ∧ M*0.95^2*R^3 ≤ 8.1e-9*D^4

variable {w D R m v r : ℝ} {p : Pair}

theorem Slab.row (a : Slab p w D R m)
    (h : 0 < r) (s : r ≤ R) (e : v = 0.95*(r/D)^2)
    (b : m ≤ if Reserve.short v then 12.2 else 11.4)
    (j : Signs p (4*r) w) (t : Tail p r D v) : Row (zoom r p) v := by
  obtain ⟨C,E,M,c,i,o,u,q,x,y⟩ := a.law
  have H := (mul_le_mul_of_nonneg_left s a.support).trans a.width
  have T := a.spread.trans (mul_le_mul_of_nonneg_right b (by norm_num))
  exact ⟨zoom_valid h a.shape H a.norm j,spread_le h a.scale e T,
    fourth_le h a.scale e s a.moment,a.rate.zoom_le h s,zoom_leakage h a.scale e t,
    zoom_safe h a.shape a.support c i q (contact_price h a.scale e s c i x)
      (pulse_price h a.scale e s o u y)⟩

def dilate (D v : ℝ) := D*√(v/0.95)

theorem dilate_pos (d : 0 < D) (h : 0 < v) : 0 < dilate D v := by
  unfold dilate
  positivity

theorem dilate_eq (d : 0 < D) (h : 0 ≤ v) : v = 0.95*(dilate D v/D)^2 := by
  rw [dilate,mul_div_cancel_left₀ _ d.ne',sq_sqrt (by positivity)]
  ring

theorem dilate_le (d : 0 < D) (u : 0 ≤ R) (e : D^2*v ≤ 0.95*R^2) :
    dilate D v ≤ R := by
  rw [dilate,mul_comm,← le_div_iff₀ d,sqrt_le_iff,div_pow,div_le_div_iff₀
    (by norm_num) (by positivity)]
  exact ⟨by positivity,by linarith only [e]⟩

theorem Slab.admissible (a : Slab p w D R m) (h : 0 < v)
    (u : 0 ≤ R) (e : D^2*v ≤ 0.95*R^2)
    (b : m ≤ if Reserve.short v then 12.2 else 11.4)
    (j : Signs p (4*dilate D v) w) (t : Tail p (dilate D v) D v) :
    ∃ n : Pair, Row n v :=
  ⟨_,a.row (dilate_pos a.scale h) (dilate_le a.scale u e)
    (dilate_eq a.scale h.le) b j t⟩

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.Slab.row
#check @Filtration.dilate_le
#check @Filtration.Slab.admissible
#print axioms Filtration.Slab.row
#print axioms Filtration.dilate_le
#print axioms Filtration.Slab.admissible
