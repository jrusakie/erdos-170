module

public import Ruler170.EncloseBox

/-!
# Adaptive Horner certificates

All bisections overlap at the midpoint. The proof does not assume
that either endpoint of the normalized interval is positive.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

def eval : List ℤ → ℝ → ℝ
  | [],_ => 0
  | a::s,x => (a:ℝ) + x * eval s x

def enclosure (b : Box) : List ℤ → Box
  | [] => ⟨0,0⟩
  | a::s => b.step (enclosure b s) a

theorem enclosure_ok {b : Box} {x : ℝ} (h : b.Holds ((unit:ℝ)*x)) (z : List ℤ) :
    (enclosure b z).Holds (eval z x) := by
  induction z with
  | nil => simp [enclosure,Box.Holds,eval]
  | cons a s ih => exact Box.hop h ih a

def million : ℤ := 10^6
def fits (d : ℤ) (y b : Box) :=
  decide (y.l*d ≤ million*b.l ∧ million*b.r ≤ y.r*d)

def run (z : List ℤ) (d : ℤ) (y : Box) : ℕ → Box → Bool
  | 0,b => fits d y (enclosure b z)
  | n+1,b =>
    if fits d y (enclosure b z) then true else
      let m := (b.l+b.r)/2
      run z d y n ⟨b.l,m⟩ && run z d y n ⟨m,b.r⟩

theorem fits_ok {d : ℤ} {y b : Box} {x : ℝ} (p : 0 < (d:ℝ)) (H : b.Holds x)
    (e : fits d y b = true) : y.Holds ((million:ℝ)*(x/d)) := by
  obtain ⟨a,c⟩ := of_decide_eq_true e
  have hp : (0:ℝ) ≤ million := by norm_num [million]
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ p).mpr (le_trans (by exact_mod_cast a) (mul_le_mul_of_nonneg_left H.1 hp)),
    (div_le_iff₀ p).mpr ((mul_le_mul_of_nonneg_left H.2 hp).trans (by exact_mod_cast c))⟩

theorem sound {z : List ℤ} {d : ℤ} {y b : Box} {n : ℕ} {x : ℝ}
    (p : 0 < (d:ℝ)) (h : b.Holds ((unit:ℝ)*x)) (t : run z d y n b = true) :
    y.Holds ((million:ℝ)*(eval z x/d)) := by
  induction n generalizing b with
  | zero => exact fits_ok p (enclosure_ok h z) t
  | succ n ih =>
    rw [run] at t
    split at t
    · exact fits_ok p (enclosure_ok h z) (by assumption)
    rw [Bool.and_eq_true] at t
    rcases le_total ((unit:ℝ)*x) (((b.l+b.r)/2:ℤ):ℝ) with l|l
    · refine ih ?_ t.1
      exact ⟨h.1,l⟩
    refine ih ?_ t.2
    exact ⟨l,h.2⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.sound
