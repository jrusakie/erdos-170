module

public import Ruler170.HornerRows
public import Ruler170.JumpIntegral

/-!
# Exact integrations in one and two variables

No interpolation or choice of a generic point is required. The shift is
kept as a coefficient through the integration in the inner variable.
-/

@[expose] public section
open MeasureTheory Polynomial

namespace Ruler170.Exact
open PolynomialTrial

namespace Meaning

variable {A : Type} [Zero A] [Add A] [Mul A] [Neg A] (M : Meaning A)

theorem integrate (q : ℚ → A) (hq : ∀ a, M.read (q a) = (a:ℝ))
    (l r : A) (n : ℕ) (f : Row A) :
    (∫ x in M.read l..M.read r, x^n * M.val f x) =
      M.read (Row.primitive q l r n f) := by
  induction f generalizing n with
  | nil => simp only [val_nil,mul_zero,intervalIntegral.integral_zero,Row.primitive,M.nil]
  | cons a f ih =>
    have e : (fun x : ℝ ↦ x^n * M.val (.cons a f) x) =
        (fun x ↦ M.read a * x^n + x^(n+1)*M.val f x) := by
      funext x
      rw [val_cons,pow_succ]
      ring
    rw [e,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,
      ih,Row.primitive,M.add,M.mul,M.mul,M.add,M.neg,M.power _ _ (by rw [hq,Rat.cast_one]),
      M.power _ _ (by rw [hq,Rat.cast_one]),hq]
    · push_cast
      ring
    · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    · exact ((continuous_id.pow (n+1)).mul (M.continuous f)).intervalIntegrable _ _

theorem primitive (q : ℚ → A) (hq : ∀ a, M.read (q a) = (a:ℝ))
    (l r : A) (f : Row A) :
    (∫ x in M.read l..M.read r, M.val f x) =
      M.read (Row.primitive q l r 0 f) := by
  simpa only [pow_zero,one_mul] using M.integrate q hq l r 0 f

end Meaning

namespace Poly

def variableX : Poly := .cons 0 (.scalar 1)

def atQ (p : Poly) (x : ℚ) : ℚ := p.plug id x

def area (p : Poly) (l r : ℚ) : ℚ := Row.primitive id l r 0 p

def kernel (p q : Poly) : Row Poly :=
  let Z : Row Poly := .cons 0 (.scalar (.scalar 1))
  let T : Row Poly := .scalar variableX
  (p.plug (fun a ↦ Row.scalar (Row.scalar a)) Z) * (q.plug (fun a ↦ Row.scalar (Row.scalar a)) (Z+T))

def inner (p q : Poly) (c d : ℚ) : Poly :=
  Row.primitive Row.scalar (.scalar d + -variableX) (.scalar c) 0 (kernel p q)

noncomputable def val (p : Poly) (x : ℝ) := Meaning.rational.val p x

noncomputable def atPoint (t : ℝ) := Meaning.rational.atPoint t

theorem scalar_eq (t : ℝ) (q : ℚ) :
    (atPoint t).read (Row.scalar q) = (q:ℝ) :=
  Meaning.rational.val_scalar t q

theorem var (t : ℝ) : (atPoint t).read variableX = t := by
  change Meaning.rational.val (.cons 0 (.scalar 1)) t = t
  rw [Meaning.val_cons,Meaning.val_scalar]
  change ((0:ℚ):ℝ) + t * ((1:ℚ):ℝ) = t
  simp

theorem eval (p : Poly) (x : ℚ) : (atQ p x : ℝ) = val p x :=
  Meaning.rational.plug Meaning.rational id (fun _ ↦ rfl) x p

theorem integral (p : Poly) (a b : ℚ) :
    (∫ x in (a:ℝ)..(b:ℝ), val p x) = (area p a b:ℝ) :=
  Meaning.rational.primitive id (fun _ ↦ rfl) a b p

theorem kernel_val (p q : Poly) (t x : ℝ) :
    (atPoint t).val (kernel p q) x = val p x * val q (x+t) := by
  let M := atPoint t
  let Z : Row Poly := .cons 0 (.scalar (.scalar 1))
  let T : Row Poly := .scalar variableX
  have E : ∀ a, M.read (Row.scalar a) = Meaning.rational.read a := scalar_eq t
  have B : ∀ a, (M.atPoint x).read (Row.scalar a) = M.read a := M.val_scalar x
  have L : (M.atPoint x).read Z = x := by
    change M.val Z x = _
    rw [show Z = .cons 0 (.scalar (.scalar 1)) from rfl,Meaning.val_cons,M.nil,Meaning.val_scalar]
    rw [show M.read (Row.scalar 1) = ((1 : ℚ):ℝ) from scalar_eq t 1]
    simp
  have U : (M.atPoint x).read (Z+T) = x+t := by
    rw [(M.atPoint x).add,L,show T = .scalar variableX from rfl,B]
    exact congrArg (x+·) (var t)
  have C : ∀ a, (M.atPoint x).read (Row.scalar (Row.scalar a)) = Meaning.rational.read a :=
    fun a ↦ (B _).trans (E a)
  change (M.atPoint x).read ((p.plug (fun a ↦ Row.scalar (Row.scalar a)) Z) * (q.plug (fun a ↦ Row.scalar (Row.scalar a)) (Z+T))) = _
  rw [(M.atPoint x).mul,Meaning.rational.plug (M.atPoint x) _ C,
    Meaning.rational.plug (M.atPoint x) _ C,L,U]
  rfl

theorem inner_eval (p q : Poly) (c d : ℚ) (t : ℝ) :
    val (inner p q c d) t =
      ∫ x in (d:ℝ)-t..(c:ℝ), val p x * val q (x+t) := by
  change (atPoint t).read (Row.primitive Row.scalar _ _ 0 _) = _
  rw [← (atPoint t).primitive Row.scalar (scalar_eq t), (atPoint t).add,
    (atPoint t).neg,scalar_eq,scalar_eq,var]
  simp_rw [kernel_val,sub_eq_add_neg]

end Poly
end Ruler170.Exact
