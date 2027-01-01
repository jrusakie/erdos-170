module

public import Ruler170.StripTrio

/-! Verificación de columnas por bloques sin perder el índice del término. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

variable {p : Panel} {Z j k i m : ℕ} {u : List ℤ}

theorem check_append (q : List ℤ)
    (a : check p Z j k i q = true) (b : check p Z j k (i+q.length) u = true) :
    check p Z j k i (q++u) = true := by
  induction q generalizing i with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using b
  | cons x q ih =>
    rw [check,Bool.and_eq_true] at a
    rw [List.cons_append,check,Bool.and_eq_true]
    exact ⟨a.1, ih a.2 (by rw [List.length_cons,show i+(q.length+1)=i+1+q.length by omega] at b;exact b)⟩

def slice (p : Panel) (Z j k : ℕ) (u : List ℤ) (i m : ℕ) :=
  check p Z j k i ((u.drop i).take m)

theorem joined (h : i+m ≤ u.length) (a : slice p Z j k u i m = true)
    (b : check p Z j k (i+m) (u.drop (i+m)) = true) :
    check p Z j k i (u.drop i) = true := by
  have H := check_append (u:=(u.drop i).drop m) _ (show check p Z j k i
      ((u.drop i).take m) = true from a)
  rw [List.take_append_drop,List.length_take,List.length_drop,min_eq_left (by omega : m ≤ u.length-i),
    List.drop_drop] at H
  exact H b

theorem pieces (h : u.length ≤ 200 ∧ Z ≤ 2*u.length+1 ∧
      Z^(2*u.length+j)*10^10 ≤ (2*u.length+j).factorial)
    (a : check p Z j k 0 (u.drop 0) = true) : calibrated p Z j k u = true := by
  simpa only [calibrated,Bool.and_eq_true,decide_eq_true_eq,List.drop_zero] using And.intro a h

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.check_append
#check @Ruler170.FinitePoly.Strip.joined
#check @Ruler170.FinitePoly.Strip.pieces
#print axioms Ruler170.FinitePoly.Strip.check_append
#print axioms Ruler170.FinitePoly.Strip.joined
#print axioms Ruler170.FinitePoly.Strip.pieces
