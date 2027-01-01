module

public import Ruler170.LaplaceAnchor

/-! Cinco centros y radios para las filas acopladas. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

inductive Site where
  | one | two | three | four | moved
  deriving DecidableEq

def Site.pole : Site → Pole
  | .one => ⟨b1,data1,⟨14563747622,-94392775564⟩,3530⟩
  | .two => ⟨b2,data2,⟨7081598307,-58483709963⟩,5260⟩
  | .three => ⟨b3,data3,⟨4298857420,-42599007270⟩,6960⟩
  | .four => ⟨b4,data4,⟨2923640527,-33549163946⟩,8630⟩
  | .moved => ⟨b4x,data4x,⟨2800306865,-33621046744⟩,4723⟩

theorem Site.sound (j : Site) : j.pole.Sound := by
  cases j with
  | one =>
    apply Pole.certify _ ok1 data1_ok
    · norm_num [Pole.s,pole,im_point,b1,D]
    · simp only [pole,Pole.s,Pole.offset,proxy_re,proxy_im,re_point,im_point]
      norm_num [data1,b1,D,Gaussian.unit]
    · intro μ _ hf hc
      simpa only [pole,Pole.s,show (↑(3530:ℕ) : ℝ) / 10^6 = 0.00353 by norm_num] using
        first_product hf hc
  | two =>
    apply Pole.certify _ ok2 data2_ok
    · norm_num [Pole.s,pole,im_point,b2,D]
    · simp only [pole,Pole.s,Pole.offset,proxy_re,proxy_im,re_point,im_point]
      norm_num [data2,b2,D,Gaussian.unit]
    · intro μ _ hf hc
      simpa only [pole,Pole.s,show (↑(5260:ℕ) : ℝ) / 10^6 = 0.00526 by norm_num] using
        (product_small hf hc ok2.real ok2.imag).trans second_small
  | three =>
    apply Pole.certify _ ok3 data3_ok
    · norm_num [Pole.s,pole,im_point,b3,D]
    · simp only [pole,Pole.s,Pole.offset,proxy_re,proxy_im,re_point,im_point]
      norm_num [data3,b3,D,Gaussian.unit]
    · intro μ _ hf hc
      simpa only [pole,Pole.s,show (↑(6960:ℕ) : ℝ) / 10^6 = 0.00696 by norm_num] using
        product3 hf hc
  | four =>
    apply Pole.certify _ ok4 data4_ok
    · norm_num [Pole.s,pole,im_point,b4,D]
    · simp only [pole,Pole.s,Pole.offset,proxy_re,proxy_im,re_point,im_point]
      norm_num [data4,b4,D,Gaussian.unit]
    · intro μ _ hf hc
      simpa only [pole,Pole.s,show (↑(8630:ℕ) : ℝ) / 10^6 = 0.00863 by norm_num] using
        product4 hf hc
  | moved =>
    apply Pole.certify _ ok4x data4x_ok
    · norm_num [Pole.s,pole,im_point,b4x,D]
    · simp only [pole,Pole.s,Pole.offset,proxy_re,proxy_im,re_point,im_point]
      norm_num [data4x,b4x,D,Gaussian.unit]
    · intro μ _ hf hc
      simpa only [pole,Pole.s,show (↑(4723:ℕ) : ℝ) / 10^6 = 0.004723 by norm_num] using
        adjusted_product hf hc

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Site.sound
#print axioms Site.sound
