module

public import Ruler170.RapidScaling

/-!
# Size of the rational convolution before and after trimming

Use the largest coefficient length plus its outer index for rows in two
variables. An operation which multiplies by a linear polynomial then costs
one unit, including the zero padding actually present in the implementation.
-/

@[expose] public section
namespace Ruler170.Rapid.Construct.Footprint
open Exact

def span (p : Poly) := (entries p).length

@[simp] theorem span_nil : span .nil = 0 := rfl
@[simp] theorem span_cons (a : ℚ) (p : Poly) : span (.cons a p) = span p + 1 := rfl
@[simp] theorem span_scalar (a : ℚ) : span (.scalar a) = 1 := rfl

theorem span_add (p q : Poly) : span (p+q) = max (span p) (span q) := by
  change span (Exact.Row.join p q) = _
  induction p generalizing q with
  | nil => simp [Exact.Row.join]
  | cons a p ih =>
    cases q with
    | nil => simp [Exact.Row.join]
    | cons b q =>
      rw [Exact.Row.join,span_cons,ih,span_cons,span_cons]
      omega

@[simp] theorem span_neg (p : Poly) : span (-p) = span p := by
  change span p.opposite = _
  induction p <;> simp [Exact.Row.opposite, *]

@[simp] theorem span_scale (p : Poly) (a : ℚ) : span (p.scale a) = span p := by
  induction p <;> simp [Exact.Row.scale, *]

theorem span_mul (p q : Poly) : span (p*q) ≤ span p + (span q - 1) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    change span (q.scale a + .cons 0 (p*q)) ≤ _
    rw [span_add,span_scale,span_cons,span_cons]
    omega

theorem span_prepend (a : ℚ) (p : Poly) : span (Poly.prepend a p) ≤ span p+1 := by
  cases p with
  | nil => rw [Poly.prepend]; split <;> simp
  | cons b q => exact le_rfl

theorem span_trim (p : Poly) : span p.trim ≤ span p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [Poly.trim,span_cons]
    exact (span_prepend _ _).trans (Nat.succ_le_succ ih)

abbrev Double := Exact.Row Poly

def weight : Double → ℕ
  | .nil => 0
  | .cons a p => max (span a) (weight p+1)

theorem weight_add (p q : Double) : weight (p+q) = max (weight p) (weight q) := by
  change weight (Exact.Row.join p q) = _
  induction p generalizing q with
  | nil => simp [Exact.Row.join,weight]
  | cons a p ih =>
    cases q with
    | nil => simp [Exact.Row.join,weight]
    | cons b q =>
      rw [Exact.Row.join,weight,span_add,ih,weight,weight]
      omega

theorem weight_scale (p : Double) (a : Poly) :
    weight (p.scale a) ≤ max 1 (span a) + (weight p - 1) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons b p ih =>
    rw [Exact.Row.scale,weight,weight]
    have h := span_mul a b
    cases p with
    | nil =>
      rw [Exact.Row.scale,weight]
      omega
    | cons c p =>
      have hpos : 1 ≤ weight (.cons c p) := by rw [weight]; omega
      omega

theorem weight_mul (p q : Double) :
    weight (p*q) ≤ weight p + (weight q - 1) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    change weight (q.scale a + .cons 0 (p*q)) ≤ _
    rw [weight_add,weight,weight,show span 0 = 0 from rfl]
    have h := weight_scale q a
    omega

def inject (a : ℚ) : Double := .scalar (.scalar a)

theorem weight_plug (p : Poly) {z : Double} (h : weight z ≤ 2) :
    weight (p.plug inject z) ≤ span p + 1 := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [Exact.Row.plug,weight_add,show weight (inject a) = 1 from rfl,span_cons]
    have H := weight_mul z (p.plug inject z)
    omega

theorem kernel_size (p q : Poly) :
    weight (Poly.kernel p q) ≤ span p + span q + 1 := by
  let Z : Double := .cons 0 (.scalar (.scalar 1))
  let T : Double := .scalar Poly.variableX
  have P := weight_plug p (show weight Z ≤ 2 from le_rfl)
  have Q := weight_plug q (show weight (Z+T) ≤ 2 from le_rfl)
  change weight (p.plug inject Z * q.plug inject (Z+T)) ≤ _
  exact (weight_mul _ _).trans (by omega)

theorem power_size (u a : Poly) (hu : span u ≤ 1) (ha : span a ≤ 2) (n : ℕ) :
    span (Exact.Row.power u a n) ≤ n+1 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Exact.Row.power]
    exact (span_mul _ _).trans (by omega)

theorem primitive_size {l r : Poly} (hl : span l ≤ 2) (hr : span r ≤ 2) (p : Double) (n : ℕ) :
    span (Exact.Row.primitive Exact.Row.scalar l r n p) ≤ weight p+n+1 := by
  induction p generalizing n with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    rw [Exact.Row.primitive,span_add,weight,max_le_iff]
    constructor
    · have R := power_size (.scalar 1) r le_rfl hr (n+1)
      have L := power_size (.scalar 1) l le_rfl hl (n+1)
      refine (span_mul _ _).trans ?_
      rw [span_scalar,Nat.sub_self,Nat.add_zero]
      refine (span_mul _ _).trans ?_
      rw [span_add,span_neg]
      omega
    exact (ih (n+1)).trans (by omega)

theorem pair_size (j k : Gate) :
    span (j.pair k).p ≤ span j.p + span k.p + 2 := by
  simp only [Gate.pair,span_neg]
  refine (span_trim _).trans ?_
  unfold Poly.inner
  refine (primitive_size ?_ ?_ _ _).trans ?_
  · rw [span_add,span_scalar,span_neg]
    exact le_rfl
  · rw [span_scalar]; decide
  have H := kernel_size j.p k.p
  omega

end Ruler170.Rapid.Construct.Footprint
#print axioms Ruler170.Rapid.Construct.Footprint.pair_size
