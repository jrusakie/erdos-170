module

public import Ruler170.FilterProfile

/-! La correlación orientada de dos densidades representa el producto de los factores. -/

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

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



def act (m : Factor) := lift m.pos - lift m.neg

theorem cross_read (m n : Factor) (q : Test) :
    Shares.cross m n q.val = read q (Borel.corr (act n) (act m)) := by
  have E (u v z : X) :
      read q (Borel.corr u (v-z)) = read q (Borel.corr u v) - read q (Borel.corr u z) :=
    _root_.map_sub ((read q).comp (Borel.corr u)) v z
  have D (u v z : X) :
      read q (Borel.corr (u-v) z) = read q (Borel.corr u z) - read q (Borel.corr v z) :=
    _root_.map_sub ((read q).comp (Borel.corr.flip z)) u v
  have L (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      read q (Borel.corr (lift ν) (lift μ)) = against μ ν q.val := by
    rw [← read_right,Borel.evaluate]
    exact integral_congr_ae (ae_of_all _ fun t ↦ mean_apply ν q t)
  rw [act,act,E,D,D,L,L,L,L]
  rfl

theorem factor_corr {f g : ℝ → ℝ} (s : Signal f) (t : Signal g) (q : Test) :
    Shares.cross (densityFactor t) (densityFactor s) q.val =
      ∫ x, Stationary.corr f g x * q.val x := by
  rw [cross_read]
  exact AtZero.corr_read (f:=⟨f,s.good⟩) (g:=⟨g,t.good⟩) s.first t.first q

theorem corr_signal {f g : ℝ → ℝ} (s : Signal f) (t : Signal g) :
    Signal (Stationary.corr f g) :=
  ⟨overlap_good s.first t.good,
    AtZero.corr_int (f:=⟨f,s.good⟩) (g:=⟨g,t.good⟩) s.first t.first⟩

theorem corr_mass {f g : ℝ → ℝ} (s : Signal f) (t : Signal g) :
    (∫ x, Stationary.corr f g x) = (∫ x, f x) * ∫ x, g x := by
  have H := AtZero.corr_read (f:=⟨f,s.good⟩) (g:=⟨g,t.good⟩) s.first t.first (fixed 1)
  have E : right (signed f s.first) (fixed 1) = fixed (∫ x, f x) := by
    apply Subtype.ext
    funext x
    rw [AtZero.low_eval (f:=⟨f,s.good⟩) s.first]
    simp [Borel.fixed]
  rw [← read_right,E,read_fixed,total_signed] at H
  simpa only [Borel.fixed,mul_one] using H.symm

abbrev Pair := Fin 2 → ℝ → ℝ

def kernel (n : Pair) (a : ℝ) (t : ℝ) :=
  ∑ i, Stationary.corr (n i) (tilted a (n i)) t

def squareMass (n : Pair) := ∑ i, (∫ x, n i x)^2

variable {n : Pair} (s : ∀ i, Shape (n i))

include s in
theorem kernel_signal (a : ℝ) : Signal (kernel n a) := by
  have e i := corr_signal (s i).regular ((s i).tilt a)
  unfold kernel
  simp only [Fin.sum_univ_two]
  exact ⟨(e 0).good.add (e 1).good,(e 0).first.add (e 1).first⟩

include s in
theorem kernel_mass : (∫ x, kernel n 0 x) = squareMass n := by
  simp only [kernel,tilted_zero,squareMass]
  rw [integral_finsetSum _ (fun i _ ↦ (corr_signal (s i).regular (s i).regular).first)]
  exact Finset.sum_congr rfl fun i _ ↦ (corr_mass (s i).regular (s i).regular).trans
    (pow_two _).symm

theorem kernel_even (n : Pair) (x : ℝ) : kernel n 0 (-x) = kernel n 0 x := by
  simp only [kernel,tilted_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Stationary.corr
  rw [← integral_add_right_eq_self (fun z ↦ n i z * n i (z+ -x)) x]
  simp only [add_neg_cancel_right,mul_comm]

include s in
theorem kernel_off (a t : ℝ) (h : t ∉ Icc (-0.11) 0.11) : kernel n a t = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae ?_
  filter_upwards with x
  change n i x * tilted a (n i) (x+t) = 0
  by_cases e : x ∈ Icc (-0.055:ℝ) 0.055
  · have H : x+t ∉ Icc (-0.055:ℝ) 0.055 := fun p ↦ h
      ⟨by linarith only [p.1,e.2],by linarith only [p.2,e.1]⟩
    simp [tilted,(s i).off _ H]
  rw [(s i).off _ e,zero_mul]

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.cross_read
#check @Filtration.factor_corr
#check @Filtration.kernel_signal
#check @Filtration.kernel_mass
#check @Filtration.kernel_even
#check @Filtration.kernel_off
#print axioms Filtration.cross_read
#print axioms Filtration.factor_corr
#print axioms Filtration.kernel_signal
#print axioms Filtration.kernel_mass
#print axioms Filtration.kernel_even
#print axioms Filtration.kernel_off
