module

public import Ruler170.TinyEdge

/-! Transformada de cosenos y desarrollos enteros de un polinomio en [0,1]. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

def cosine (f : ℝ → ℝ) (x : ℝ) :=
  (∫ t in (0:ℝ)..1, f t*cos (x*t))/π

structure Sheet where
  d : ℤ
  main : List ℤ
  left : List ℤ
  right : List ℤ

namespace Sheet
variable (p : Sheet)

def tab : Panel := ⟨p.d,1,p.main,p.right,[],[],[],[]⟩
def profile := p.tab.P
def image := cosine p.profile

def valid := decide (0 < p.d ∧ (jet p.left).length = (jet p.right).length) &&
  equal (insert (C 0-X) p.main) (code p.left) &&
  equal (insert (C 1-X) p.main) (code p.right)

structure Sound : Prop where
  dpos : 0 < (p.d:ℝ)
  join : Joint (jet p.left) (jet p.right)
  turn : ∀ t : ℝ, E (jet p.right) (1-t) = p.d*p.profile t

theorem sound (h : p.valid = true) : p.Sound := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨d,l⟩,a⟩,b⟩ := h
  have P : 0 < (p.d:ℝ) := by exact_mod_cast d
  have Q (t : ℝ) : E (jet p.right) (1-t) = eval p.main t := by
    have H := (insert_rep ((rep_C (1-t) 1).minus (rep_X (1-t))) p.main).eq
      (rep _ p.right) b
    rw [Int.cast_one,sub_sub_cancel] at H
    rw [jet_eval,H]
  refine ⟨P,⟨l,fun t ↦ ?_⟩,fun t ↦ ?_⟩
  · have H := (insert_rep ((rep_C (-t) 0).minus (rep_X (-t))) p.main).eq (rep _ p.left) a
    rw [Int.cast_zero,zero_sub,neg_neg] at H
    rw [Q,jet_eval,H]
  rw [Q]
  change _ = _ * (eval p.main t / p.d)
  field_simp

theorem value (h : p.Sound) {x : ℝ} (a : 0 < x) :
    (p.d:ℝ)*(π*p.image x) =
      (phase x 1*Strip.edge (handle x) (jet p.right)).re -
      (Strip.edge (handle x) (jet p.left)).re := by
  have C : Continuous (fun t ↦ (E (jet p.right) (1-t):ℂ)*phase x t) := by
    have := E_cont (jet p.right)
    unfold phase
    fun_prop
  rw [← Complex.sub_re,← integral_eq a h.join,integral,intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans ?_ (integral_re (C.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  rw [image,cosine,mul_div_cancel₀ _ pi_ne_zero,intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change _ = ((E (jet p.right) (1-t):ℂ)*phase x t).re
  rw [h.turn,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase,Complex.exp_ofReal_mul_I_re,
    cos_neg]
  ring

end Sheet

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.Sheet.sound
#check @Ruler170.FinitePoly.Tiny.Sheet.value
#print axioms Ruler170.FinitePoly.Tiny.Sheet.sound
#print axioms Ruler170.FinitePoly.Tiny.Sheet.value
