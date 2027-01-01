module

public import Ruler170.TrialTape

/-!
# Finite bounds including both sides of every jump

Use the coefficient one-norm of the nonconstant part after pullback to
the unit interval centred at zero. A list can insert arbitrarily many
additional cuts. Each cell has two independent endpoint checks.
-/

@[expose] public section
open Polynomial Set
noncomputable section

namespace Ruler170.PolynomialTrial

def weight (p : ℚ[X]) : ℚ := ∑ i ∈ p.support, |p.coeff i|

theorem ev_bound (p : ℚ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |ev x p| ≤ (weight p : ℝ) := by
  change |p.eval₂ (algebraMap ℚ ℝ) x| ≤ _
  rw [eval₂_eq_sum,Polynomial.sum]
  change |∑ i ∈ p.support, (p.coeff i : ℝ) * x^i| ≤ _
  unfold weight
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

def rescale (p : ℚ[X]) (l r : ℚ) : ℚ[X] :=
  p.comp (C ((l+r)/2) + C ((r-l)/2) * X)

def mid (p : ℚ[X]) (l r : ℚ) : ℚ := (rescale p l r).coeff 0

def rad (p : ℚ[X]) (l r : ℚ) : ℚ :=
  weight (rescale p l r - C (mid p l r))

theorem open_range (p : ℚ[X]) {l r : ℚ} {t : ℝ} (ht : t ∈ Ioo (l : ℝ) r) :
    |ev t p - (mid p l r : ℝ)| ≤ (rad p l r : ℝ) := by
  let u := (2*t - l - r) / (r - l : ℝ)
  have hl := ht.1
  have hr := ht.2
  have d : 0 < (r - l : ℝ) := sub_pos.mpr (hl.trans hr)
  have hu : |u| ≤ 1 := by
    unfold u
    rw [abs_le,le_div_iff₀ d,div_le_iff₀ d]
    constructor <;> linarith
  have E : ((l : ℝ)+r)/2 + ((r : ℝ)-l)/2*u = t := by
    unfold u
    field_simp
    ring
  have B := ev_bound (rescale p l r - C (mid p l r)) hu
  rw [map_sub,ev_C,rescale,ev_comp,map_add,map_mul,ev_C,ev_C,ev_X] at B
  push_cast at B
  rw [E] at B
  exact B

/-- A finite chain with prescribed endpoints. -/
def chain (P : ℚ → ℚ → Prop) (b : ℚ) : ℚ → List ℚ → Prop
  | a, [] => P a b
  | a, x :: xs => P a x ∧ chain P b x xs

theorem chain_iff {P : ℚ → ℚ → Prop} {a b : ℚ} {xs : List ℚ} {x : ℚ} :
    chain P b a (x :: xs) ↔ P a x ∧ chain P b x xs := Iff.rfl

theorem chain_apply {P : ℚ → ℚ → Prop} {Q : ℝ → Prop}
    (loc : ∀ l r, P l r → ∀ t ∈ Icc (l : ℝ) r, Q t)
    {a b : ℚ} {xs : List ℚ} (h : chain P b a xs) :
    ∀ t ∈ Icc (a : ℝ) b, Q t := by
  induction xs generalizing a with
  | nil => exact loc a b h
  | cons x xs ih =>
    intro t ht
    rcases le_total t (x : ℝ) with hx|hx
    · exact loc a x h.1 t ⟨ht.1,hx⟩
    · exact ih h.2 t ⟨hx,ht.2⟩

namespace Tape

structure LocalBounds (f : Tape) (L U l r : ℚ) : Prop where
  ordered : l ≤ r
  cuts : f.Clear l r
  left : f.atQ l ∈ Icc L U
  right : f.atQ r ∈ Icc L U
  lo : L ≤ mid (f.cell l r) l r - rad (f.cell l r) l r
  hi : mid (f.cell l r) l r + rad (f.cell l r) l r ≤ U

/-- The witnesses are just rational interior breaks. -/
def Bounds (f : Tape) (a b L U : ℚ) : Prop :=
  ∃ xs, chain (f.LocalBounds L U) b a xs

def Small (f : Tape) (a b e : ℚ) : Prop := f.Bounds a b (-e) e

theorem LocalBounds.sound {f : Tape} {L U l r : ℚ} (h : f.LocalBounds L U l r)
    (t : ℝ) (ht : t ∈ Icc (l : ℝ) r) : f.run t ∈ Icc (L : ℝ) U := by
  rcases ht.1.eq_or_lt with he|hl
  · rw [← he,rat,mem_Icc]
    exact_mod_cast h.left
  rcases ht.2.eq_or_lt with he|hr
  · rw [he,rat,mem_Icc]
    exact_mod_cast h.right
  have hi : t ∈ Ioo (l : ℝ) r := ⟨hl,hr⟩
  rw [stable h.cuts hi]
  have A := abs_le.mp (open_range (f.cell l r) hi)
  have B : (L : ℝ) ≤ mid (f.cell l r) l r - (rad (f.cell l r) l r : ℝ) := by
    exact_mod_cast h.lo
  have D : (mid (f.cell l r) l r : ℝ) + rad (f.cell l r) l r ≤ U := by
    exact_mod_cast h.hi
  constructor <;> linarith

theorem Bounds.sound {f : Tape} {a b L U : ℚ} (h : f.Bounds a b L U) :
    ∀ t ∈ Icc (a : ℝ) b, f.run t ∈ Icc (L : ℝ) U := by
  obtain ⟨xs,hx⟩ := h
  exact chain_apply (Q := fun t ↦ f.run t ∈ Icc (L : ℝ) U)
    (fun _ _ h' ↦ LocalBounds.sound h') hx

theorem Small.sound {f : Tape} {a b e : ℚ} (h : f.Small a b e)
    (t : ℝ) (ht : t ∈ Icc (a : ℝ) b) : |f.run t| ≤ e := by
  have B := Bounds.sound h t ht
  rw [abs_le]
  simpa only [mem_Icc,Rat.cast_neg] using B

end Tape
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Tape.Bounds.sound
