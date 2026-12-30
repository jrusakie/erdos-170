module

public import Ruler170.ExactGate

/-!
# Arithmetic on lists of jumps

Two equal cuts can be combined only when they use the same endpoint bit.
Combine them as we go. Keeping both traces also gives an expansion by left
jumps after restricting to an interval.
-/

@[expose] public section
open MeasureTheory Set

namespace Ruler170.Exact
open PolynomialTrial

abbrev Curve := List Gate

namespace Curve

def scale (q : ℚ) (f : Curve) : Curve := f.map fun j ↦ j.coeff q

def after (c : Cut) (f : Curve) : Curve := f.map fun j ↦ j.after c

def band (a b : Cut) (f : Curve) : Curve := after a f ++ scale (-1) (after b f)

def strip (a b : ℚ) (f : Curve) : Curve := band ⟨a,true⟩ ⟨b,false⟩ f

def sample (f : Curve) (x : ℚ) : ℚ := (f.map fun j ↦ j.atQ x).sum

def total (f : Curve) (a b : ℚ) : ℚ := (f.map fun j ↦ j.area a b).sum

def merge (i : Gate) : Curve → Curve
  | [] => [i]
  | j :: js =>
    if i.cut.x = j.cut.x ∧ i.cut.closed = j.cut.closed then ⟨j.cut,i.p+j.p⟩ :: js
    else j :: merge i js

def pack (f : Curve) : Curve := f.foldr merge []

noncomputable def val (f : Curve) (x : ℝ) : ℝ := (f.map fun j ↦ j.val x).sum
noncomputable def free (f : Curve) (x : ℝ) : ℝ := (f.map fun j ↦ j.p.val x).sum

def Balanced (f : Curve) : Prop := ∀ t, free f t = 0

variable (f g : Curve) (i j : Gate) (t : ℝ) (q : ℚ)

theorem val_nil : val [] t = 0 := rfl
theorem val_cons : val (j::f) t = j.val t + val f t := by simp [val]
theorem free_cons : free (j::f) t = j.p.val t + free f t := by simp [free]
theorem val_add : val (f++g) t = val f t + val g t := by simp [val]
theorem free_add : free (f++g) t = free f t + free g t := by simp [free]

theorem val_scale : val (scale q f) t = q * val f t := by
  induction f with
  | nil => simp [scale,val]
  | cons i f h =>
    change val (i.coeff q :: scale q f) t = _
    rw [val_cons,Gate.coeff_val,h,val_cons,mul_add]

theorem free_scale : free (scale q f) t = q * free f t := by
  induction f with
  | nil => simp [scale,free]
  | cons i f h =>
    change free (i.coeff q :: scale q f) t = _
    rw [free_cons,h,free_cons,mul_add]
    exact congrArg (· + _) (Poly.val_scale i.p q t)

theorem val_after (c : Cut) : val (after c f) t = if c.onR t then val f t else 0 := by
  induction f with
  | nil => simp [after,val]
  | cons i f h =>
    change val (i.after c :: after c f) t = _
    rw [val_cons,Gate.after_val,h,val_cons]
    split <;> simp

theorem free_after (c : Cut) : free (after c f) t = free f t := by
  induction f with
  | nil => rfl
  | cons i f h =>
    change free (i.after c :: after c f) t = _
    rw [free_cons,h,free_cons]; rfl

theorem balanced_band (a b : Cut) : Balanced (band a b f) := by
  intro x
  rw [band,free_add,free_scale,free_after,free_after]
  simp

theorem val_band (a b : Cut) : val (band a b f) t =
    (if a.onR t then val f t else 0) - (if b.onR t then val f t else 0) := by
  rw [band,val_add,val_scale,val_after,val_after]
  rw [Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg]

theorem val_strip {a b : ℚ} (h : a ≤ b) :
    val (strip a b f) t = (Icc (a:ℝ) b).indicator (val f) t := by
  have H : (a:ℝ) ≤ b := by exact_mod_cast h
  rw [strip,val_band]
  by_cases e : (a:ℝ) ≤ t
  · rcases le_or_gt t (b:ℝ) with l|l
    · simp [Cut.onR,e,not_lt.mpr l,indicator_of_mem (show t ∈ Icc (a:ℝ) b from ⟨e,l⟩)]
    simp [Cut.onR,e,l]
  have l : t < b := lt_of_not_ge e |>.trans_le H
  simp [Cut.onR,e,l.not_gt]

theorem val_sample (x : ℚ) : (sample f x:ℝ) = val f x := by
  induction f with
  | nil => simp [sample,val]
  | cons i f h =>
    rw [show sample (i::f) x = i.atQ x + sample f x from by simp [sample],Rat.cast_add,
      Gate.atQ_eq,h,val_cons]

theorem merge_formula (w : Gate → ℝ)
    (hw : ∀ i j : Gate, i.cut = j.cut → w ⟨j.cut,i.p+j.p⟩ = w i + w j) :
    ((merge i f).map w).sum = w i + (f.map w).sum := by
  induction f with
  | nil => simp [merge]
  | cons j f h =>
    rw [merge]
    split
    next e =>
      have c : i.cut = j.cut := by
        have u : ∀ a b : Cut, a.x = b.x → a.closed = b.closed → a = b := by
          rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl
          rfl
        exact u _ _ e.1 e.2
      simp only [List.map_cons,List.sum_cons,hw i j c,add_assoc]
    next =>
      simp only [List.map_cons,List.sum_cons,h]
      ring

theorem val_pack : val (pack f) t = val f t := by
  induction f with
  | nil => rfl
  | cons i f h =>
    rw [val_cons,← h,show pack (i::f) = merge i (pack f) from rfl]
    apply merge_formula (pack f) i (fun j ↦ j.val t)
    intro a b e
    by_cases m : b.cut.onR t <;> simp [Gate.val,e,m,Poly.add]

theorem free_pack : free (pack f) t = free f t := by
  induction f with
  | nil => rfl
  | cons i f h =>
    rw [free_cons,← h,show pack (i::f) = merge i (pack f) from rfl]
    exact merge_formula (pack f) i (fun j ↦ j.p.val t) (fun a b _ ↦ Poly.add _ _ t)

end Curve
end Ruler170.Exact
