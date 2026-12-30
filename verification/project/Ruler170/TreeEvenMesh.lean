module

public import Ruler170.TreeEvenSample

/-!
# Certifying an arbitrary finite mesh of the left half

The terminal interval is tested even for an empty list. A bound on
both ends and the interpolation error give the full pointwise fact.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Even.Book
open CosInt

def need (A : Book) (turn : Bool) (l : ℤ) (a b : ℕ) : ℤ :=
  (2*(l + rotation turn) + A.count a b)*(S:ℤ)*256*(G:ℤ)^2 +
    81*(A.curv:ℤ)*S*((b:ℤ)-a)^2

def pass (A : Book) (turn : Bool) (l : ℤ) (a b : ℕ) : Bool :=
  let n := A.need turn l a b
  decide (a ≤ b ∧ b ≤ G/2 ∧ n ≤ 512*(G:ℤ)^2*A.low turn a ∧
    n ≤ 512*(G:ℤ)^2*A.low turn b)

def test (A : Book) (turn : Bool) (l : ℤ) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => A.pass turn l a b
  | a, c :: cs => A.pass turn l a c && test A turn l b c cs

noncomputable section

variable {A : Book} {l : ℤ} {turn : Bool} {a b j : ℕ}

private theorem endpoint (v : A.Valid) (hj : j ≤ G/2)
    (e : A.need turn l a b ≤ 512*(G:ℤ)^2*A.low turn j) :
    (l:ℝ) + rotation turn + A.major (point a) (point b) +
        (81/64*A.curv)*(point b-point a)^2/8 ≤ A.smooth turn (point j) := by
  have g := Gpos
  have s := pos
  have h : (A.need turn l a b:ℝ) ≤ 512*(G:ℝ)^2*(A.low turn j:ℝ) := by exact_mod_cast e
  have r := h.trans (mul_le_mul_of_nonneg_left (low_le v turn hj)
    (by positivity : 0 ≤ 512*(G:ℝ)^2))
  have eq : (A.need turn l a b:ℝ) =
      512*(G:ℝ)^2*S*((l:ℝ) + rotation turn + A.major (point a) (point b) +
        (81/64*A.curv)*(point b-point a)^2/8) := by
    unfold need
    push_cast
    rw [count_eq]
    unfold point
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ (show 0 < 512*(G:ℝ)^2*S by positivity)).mp
  rw [← eq,mul_assoc (512*(G:ℝ)^2)]
  exact r

def Across (A : Book) (turn : Bool) (l : ℤ) (a b : ℕ) : Prop :=
  ∀ x ∈ Icc (point a) (point b), (l:ℝ) + rotation turn + A.major x x ≤ A.smooth turn x

theorem across (v : A.Valid) (h : A.pass turn l a b = true) : A.Across turn l a b := by
  obtain ⟨le,hb,u,w⟩ := of_decide_eq_true h
  intro x hx
  refine (add_le_add_right (A.major_mono hx) _).trans ?_
  exact (A.bend turn).lower hx (endpoint v (le.trans hb) u) (endpoint v hb w)

theorem Across.join {c : ℕ} (u : A.Across turn l a c) (w : A.Across turn l c b) :
    A.Across turn l a b := by
  intro x hx
  rcases le_total x (point c) with h|h
  · exact u x ⟨hx.1,h⟩
  exact w x ⟨h,hx.2⟩

theorem tested (v : A.Valid) {mesh : List ℕ} (h : A.test turn l b a mesh = true) :
    A.Across turn l a b := by
  induction mesh generalizing a with
  | nil => exact across v h
  | cons c cs ih =>
    rw [test,Bool.and_eq_true] at h
    exact (across v h.1).join (ih h.2)

theorem Across.safe (h : A.Across turn l 0 (G/2)) : A.Safe turn l := by
  unfold Across at h
  rw [point_half,show point 0 = 0 by simp [point]] at h
  exact h

theorem linear_of_test {p : Schedule} {Γ : Context} (s : Supply p)
    (price : A.paid turn l = true) {mesh : List ℕ}
    (h : A.test turn l (G/2) 0 mesh = true) :
    Linear p Γ (target turn) 0 (due turn) := by
  obtain ⟨v,hl,hr,q⟩ := checked price
  exact A.linear s v hl hr q (tested v h).safe

end
end Ruler170.Branches.Trees.Even.Book

open Ruler170.Branches.Trees.Even.Book
#check @linear_of_test
#print axioms across
#print axioms tested
#print axioms linear_of_test
