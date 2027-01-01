module

public import Ruler170.TapCubic
public import Ruler170.JointCut

/-! Diferencias segundas para el peso cúbico con primitivas empalmadas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

structure Tower (α : Type) where
  one : α
  two : α
  three : α
  four : α

def block (v : Tower ℝ) (s t : ℝ) :=
  v.one * weight t - s*v.two*(1+2*t^2) + 4*v.three*t - 4*s*v.four

def linear (s r x : ℝ) := s*x+r

def trace (P : ℝ → Tower ℝ) (s r x : ℝ) := block (P x) s (linear s r x)

def strip (f : ℝ → ℝ) (s r x : ℝ) := f x * weight (linear s r x)

structure Smooth (f : ℝ → ℝ) (P : ℝ → Tower ℝ) : Prop where
  cont : Continuous f
  first : ∀ t, HasDerivAt (fun x ↦ (P x).one) (f t) t
  second : ∀ t, HasDerivAt (fun x ↦ (P x).two) (P t).one t
  third : ∀ t, HasDerivAt (fun x ↦ (P x).three) (P t).two t
  fourth : ∀ t, HasDerivAt (fun x ↦ (P x).four) (P t).three t

def Across (f : ℝ → ℝ) (P : ℝ → Tower ℝ) (a b : ℝ) :=
  ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ r : ℝ,
  (∫ x in Ioc a b, strip f s r x) = trace P s r b - trace P s r a

variable {f g : ℝ → ℝ} {P Q : ℝ → Tower ℝ} {a b s : ℝ}

theorem Smooth.trace_D (h : Smooth f P) (hs : s = 1 ∨ s = -1) (r t : ℝ) :
    HasDerivAt (trace P s r) (strip f s r t) t := by
  have E : HasDerivAt (linear s r) s t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul s).add_const r)
  have D := E.add ((E.pow 3).const_mul (2/3))
  have D' := ((E.pow 2).const_mul 2).const_add 1
  have G := ((((h.first t).mul D).sub (((h.second t).const_mul s).mul D')).add
    (((h.third t).const_mul 4).mul E)).sub ((h.fourth t).const_mul (4*s))
  convert G using 1
  · funext x
    simp only [trace,block,weight,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  · simp only [strip,weight,Pi.pow_apply,Pi.add_apply]
    rcases hs with rfl|rfl <;> ring

theorem Smooth.across (h : Smooth f P) (t : a ≤ b) : Across f P a b := by
  intro s hs r
  exact smooth_integral (h.cont.mul (Cubic.cont.comp (show Continuous (linear s r) by
    unfold linear; fun_prop)))
    (h.trace_D hs r) t

theorem Across.congr (h : Across f P a b) (p : P a = Q a) (q : P b = Q b)
    (e : ∀ x ∈ Ioo a b, f x = g x) : Across g Q a b := by
  intro s hs r
  have M : (∫ x in Ioc a b, strip f s r x) = ∫ x in Ioc a b, strip g s r x := by
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
    exact congrArg (fun z ↦ z * weight (linear s r x)) (e x hx)
  rw [← M,h s hs,trace,trace,p,q]
  rfl

def delta (P : ℝ → Tower ℝ) (x : ℝ) := (P x).two + 4*(P x).four

def evaluate (P : ℝ → Tower ℝ) (z : ℝ) :=
  (delta P (z-dx) - 2*delta P z + delta P (z+dx) - 4*dx^2*(P z).two) / dx

theorem by_delta {z : ℝ} (p : Borel.Good f) (l : Across f P (z-dx) z)
    (r : Across f P z (z+dx)) : tap weight f z = evaluate P z := by
  have L : leftTap weight f z =
      trace P 1 (-(z-dx)) z - trace P 1 (-(z-dx)) (z-dx) := by
    rw [leftTap,← integral_Ioc_eq_integral_Ioo,← l 1 (.inl rfl)]
    simp only [strip,linear,one_mul,sub_eq_add_neg]
  have R : rightTap weight f z =
      trace P (-1) (z+dx) (z+dx) - trace P (-1) (z+dx) z := by
    rw [rightTap,← integral_Ioc_eq_integral_Ioo,← r (-1) (.inr rfl)]
    simp only [strip,linear,neg_one_mul,sub_eq_add_neg,add_comm (z+dx) (-_)]
  rw [Trace.split z p cont,L,R]
  unfold trace block linear weight evaluate delta
  ring

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.Smooth.across
#check @Cubic.Across.congr
#check @Cubic.by_delta
#print axioms Cubic.Smooth.across
#print axioms Cubic.Across.congr
#print axioms Cubic.by_delta
