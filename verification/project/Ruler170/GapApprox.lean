module

public import Ruler170.GapError

/-! Una aproximación uniforme de las correlaciones basta incluso cuando el paso tiende a cero. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

def Accurate (f g : ℝ → ℝ) :=
  ∀ x ∈ Icc (-0.16:ℝ) 0.16, |f x - g x| ≤ 0.000001

def Curves (f g : ℝ → ℝ) :=
  Bend f 0.000005 ∧ Descent g 0.000005

theorem of_approx {f g p q : ℝ → ℝ}
    (a : Accurate f p) (b : Accurate g q) (e : Bend p 0.000001)
    (j : Descent q 0.000001) : Curves f g := by
  constructor
  · intro s hs z hz
    have r := abs_le.mp (a s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
    have u := abs_le.mp (a (s+z) ⟨by linarith only [hs.1,hz.1],by linarith only [hs.2,hz.2]⟩)
    have v := abs_le.mp (a (s-z) ⟨by linarith only [hs.1,hz.2],by linarith only [hs.2,hz.1]⟩)
    linarith only [e s hs z hz,r.2,u.1,v.1]
  intro t ht s hs
  have r := abs_le.mp (b s ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
  have w := abs_le.mp (b (-s) ⟨by linarith only [hs.2],by linarith only [hs.1]⟩)
  have u := abs_le.mp (b (s+t) ⟨by linarith only [hs.1,ht.1],by linarith only [hs.2,ht.2]⟩)
  have v := abs_le.mp (b (-s+t) ⟨by linarith only [hs.2,ht.1],by linarith only [hs.1,ht.2]⟩)
  linarith only [j t ht s hs,r.1,w.1,u.2,v.2]

theorem Curves.blend {f g p q : ℝ → ℝ} (a : Curves f g) (b : Curves p q)
    {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : Curves (Spill.blend x f p) (Spill.blend x g q) := by
  constructor
  · intro s hs z hz
    simp only [Spill.blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (a.1 s hs z hz) (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left (b.1 s hs z hz) h.1]
  intro t ht s hs
  simp only [Spill.blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (a.2 t ht s hs) (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left (b.2 t ht s hs) h.1]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.of_approx
#check @Gap.Curves.blend
#print axioms Gap.of_approx
#print axioms Gap.Curves.blend
