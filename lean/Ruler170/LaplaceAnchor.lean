module

public import Ruler170.LaplaceCoupleFold

/-! Aproximación certificada de la integral uniforme en cada punto complejo. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

structure Pole where
  loc : Gaussian
  data : Trace
  value : Gaussian
  cap : ℕ

noncomputable section

def Pole.s (b : Pole) : ℂ := point b.loc
def Pole.offset (b : Pole) : ℂ := ⟨(b.value.x:ℝ)/10^12, (b.value.y:ℝ)/10^12⟩

structure Pole.Sound (b : Pole) : Prop where
  allowed : Allowed b.loc
  trace_ok : b.data.Valid b.loc
  nz : b.s ≠ 0
  close : ‖anchor b.s - b.offset‖ ≤ 100/10^12
  estimate : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], Feasible μ →
    (μ.real (Icc 0 1))^2 ≤ 2.43677664 → ‖P μ b.s‖ * ‖Q μ b.s‖ ≤ b.cap / (10^6:ℝ)

theorem approx {s z u : ℂ} (a : 0 ≤ s.re) (g : 1 ≤ ‖s‖)
    (h : ‖z - Complex.exp (-s)‖ ≤ 1/10^14)
    (r : ‖1 - z^2 - u*s‖ ≤ 9/10^11) :
    ‖anchor s - u‖ ≤ 100/10^12 := by
  have n : s ≠ 0 := norm_pos_iff.mp (by linarith only [g])
  have e : ‖Complex.exp (-s)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.neg_re,exp_le_one_iff]
    exact neg_nonpos.mpr a
  have m : ‖z+Complex.exp (-s)‖ ≤ 3 := by
    linarith only [norm_add_le z (Complex.exp (-s)),norm_le_norm_sub_add z (Complex.exp (-s)),e,h]
  apply (le_mul_of_one_le_right (norm_nonneg _) g).trans
  rw [← norm_mul,sub_mul,anchor_mul n,
    show 1 - Complex.exp (-s)^2 - u*s =
      1 - z^2 - u*s + (z - Complex.exp (-s))*(z + Complex.exp (-s)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add r (mul_le_mul h m (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem Pole.certify (b : Pole) (a : Allowed b.loc) (v : b.data = trace b.loc)
    (p : 1 ≤ b.s.im)
    (t : |1 - ((proxy b.data).re*(proxy b.data).re - (proxy b.data).im*(proxy b.data).im)
        - (b.offset.re*b.s.re - b.offset.im*b.s.im)| +
       |-( (proxy b.data).re*(proxy b.data).im + (proxy b.data).im*(proxy b.data).re )
        - (b.offset.re*b.s.im + b.offset.im*b.s.re)| ≤ 9/10^11)
    (f : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], Feasible μ →
      (μ.real (Icc 0 1))^2 ≤ 2.43677664 → ‖P μ b.s‖ * ‖Q μ b.s‖ ≤ b.cap / (10^6:ℝ)) :
    b.Sound := by
  have g : 1 ≤ ‖b.s‖ := p.trans (Complex.im_le_norm _)
  have V := valid a v
  refine ⟨a,V,norm_pos_iff.mp (by linarith only [g]),
    approx a.real g (proxy_error a V) ?_,f⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa only [sq,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,zero_sub] using t

end

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Pole.Sound
#print axioms approx
#print axioms Pole.certify
