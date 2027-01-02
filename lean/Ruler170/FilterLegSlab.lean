module

public import Ruler170.FilterLegRates

/-! Datos fijos necesarios para la banda completa de un perfil. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Affine.Spill.Filtration

structure Tags (a b c d e C E M : ℤ) (D : ℝ) : Prop where
  scale : 0 < D
  spread : D^2*(2*fee d) ≤ 11.4*0.95
  moment : D^2*0.055^2*(2*fee e+6*(fee d)^2) ≤ 0.008*0.95
  basic : Prices (fee a) (fee b) (fee c)
  posC : 0 ≤ (C:ℝ)/1000
  posE : 0 ≤ (E:ℝ)/1000
  posM : 0 ≤ (M:ℝ)/10000
  jump : ((C:ℝ)/1000*0.95^2 + (E:ℝ)/1000*0.95*1.38*D)*0.055 ≤ 0.000041*D^4
  pulse : (M:ℝ)/10000*0.95^2*0.055^3 ≤ 8.1e-9*D^4

theorem Panel.band {p : Panel} {a b c d e C E M : ℤ} {D : ℝ} (s : p.Sound)
    (t : Tally p a b c d e) (l : p.Contact C E M) (h : Tags a b c d e C E M D) :
    Slab p.single 1 D 0.055 11.4 := by
  obtain ⟨A,B,U⟩ := moments s t
  obtain ⟨P,Q⟩ := law_caps s l
  exact ⟨p.single_support s,A,zero_le_one,(one_mul _).le,h.scale,
    (mul_le_mul_of_nonneg_left B (sq_nonneg D)).trans h.spread,
    (mul_le_mul_of_nonneg_left U (by positivity)).trans h.moment,tariffs s t h.basic,
    (C:ℝ)/1000,(E:ℝ)/1000,(M:ℝ)/10000,h.posC,h.posE,h.posM,P,Q,h.jump,h.pulse⟩

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.band
#print axioms Ruler170.FinitePoly.Panel.band
