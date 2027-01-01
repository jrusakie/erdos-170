module

public import Ruler170.FilterClipMoments

/-! Las tres tarifas y los momentos del perfil en unidades de anchura uno. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Affine.Spill.Filtration

structure Prices (x y z : ℝ) : Prop where
  basic : basicFee x (0.055*y) (0.055^2*z) ≤ 0.00922
  near : nearFee x (0.055*y)^2 ≤ 0.239
  late : lateFee x (0.055*y)^2 ≤ 0.54

namespace Panel
variable {p : Panel} {a b c d e : ℤ}

theorem tariffs (s : p.Sound) (t : Tally p a b c d e)
    (j : Prices (fee a) (fee b) (fee c)) : Rates p.single 0.055 := by
  obtain ⟨A,B,C⟩ := p.abs_prices s
  have H := A.trans_le t.size
  have G := B.trans_le t.first
  have K := C.trans_le t.second
  have P := size_nn p.clip
  have Q := first_nn p.clip
  have R := second_nn p.clip
  obtain ⟨m,n,w⟩ := j
  have I : basicFee (size p.clip) (0.055*firstAbs p.clip) (0.055^2*secondAbs p.clip) ≤ 0.00922 := by
    unfold basicFee at m ⊢
    linarith only [m,H,G,K]
  have J : nearFee (size p.clip) (0.055*firstAbs p.clip) ≤ nearFee (fee a) (0.055*fee b) := by
    unfold nearFee
    linarith only [H,G]
  have L : lateFee (size p.clip) (0.055*firstAbs p.clip) ≤ lateFee (fee a) (0.055*fee b) := by
    unfold lateFee
    linarith only [H,G]
  let f : ℝ → ℝ := fun _ ↦ 0
  have o : size f = 0 := by simp [size,f]
  have r : firstAbs f = 0 := by simp [firstAbs,f]
  have u : secondAbs f = 0 := by simp [secondAbs,f]
  have E : p.single 0 = p.clip := rfl
  have F : p.single 1 = f := rfl
  have U : basicFee 0 0 0 = 0 := by norm_num [basicFee]
  have V : nearFee 0 0 = 0 := by norm_num [nearFee]
  have W : lateFee 0 0 = 0 := by norm_num [lateFee]
  constructor <;> simp only [Fin.sum_univ_two,E,F,o,r,u,mul_zero,U,V,W,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  · exact pow_le_pow_left₀ (by unfold basicFee; positivity) I 2
  · exact (pow_le_pow_left₀ (by unfold nearFee; positivity) J 2).trans n
  exact (pow_le_pow_left₀ (by unfold lateFee; positivity) L 2).trans w

theorem moments (s : p.Sound) (t : Tally p a b c d e) :
    squareMass p.single = 1 ∧ dispersion p.single ≤ 2*fee d ∧
    fourth p.single ≤ 2*fee e+6*(fee d)^2 := by
  obtain ⟨A,B,C⟩ := p.signed s
  have M := A.trans t.norm
  let f : ℝ → ℝ := fun _ ↦ 0
  have o : mass f = 0 := by simp [mass,f]
  have r : two f = 0 := by simp [two,f]
  have u : four f = 0 := by simp [four,f]
  have E : p.single 0 = p.clip := rfl
  have F : p.single 1 = f := rfl
  have J : squareMass p.single = ∑ i, (mass (p.single i))^2 := rfl
  rw [J,dispersion,fourth]
  simp only [Fin.sum_univ_two,E,F,o,r,u,M,B,C]
  have H := t.two
  have G := t.four
  have K := pow_le_pow_left₀ H.1 H.2 2
  refine ⟨by norm_num,?_,?_⟩ <;> linarith only [K,H.2,G.2]

end Panel

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Panel.tariffs
#check @Ruler170.FinitePoly.Panel.moments
#print axioms Ruler170.FinitePoly.Panel.tariffs
#print axioms Ruler170.FinitePoly.Panel.moments
