module

public import Ruler170.TreeTurnBid

/-!
# The price of a complete leaf

All three sources are expressed in the same integer units. Division
by the common scale is postponed until the final linear comparison.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel Harmonic CosInt Ruler170.Branches.Trees.Even

def den : ℕ := 10^12

structure Gate where
  k : ℕ
  u : ℕ
  v : ℕ
  bid : ℕ

def Gate.check (e : Gate) : Bool :=
  decide (1 ≤ e.k ∧ e.k ≤ 28 ∧ 10*e.bid^2 ≤ e.k*e.u*e.v)

structure Leaf where
  m : ℕ
  modes : List Mode
  gates : List Gate
  l : ℤ
  r : ℤ

def Leaf.bids (L : Leaf) : ℤ :=
  (L.modes.map Mode.bid).sum + ((L.gates.map Gate.bid).sum:ℕ)

def Leaf.budget (L : Leaf) : ℤ :=
  (2*10^21+156027794204*15610178219)*(L.m:ℤ) + 10^21*L.bids +
    15610178219*10^11*L.l + 43677664*10^13*L.r

def Leaf.paid (L : Leaf) (P : List Slice) : Bool :=
  L.modes.all (Mode.check P) && L.gates.all Gate.check &&
    decide (L.l ≤ 0 ∧ L.r ≤ 0 ∧ (den:ℤ)*10^21 ≤ 2*L.budget)

noncomputable section

def Gate.value (e : Gate) (x : ℝ) :=
  (e.u:ℝ)*(left (Even.cut e.k)).val x + (e.v:ℝ)*(right (Even.cut e.k)).val x

def pulse (M : List Mode) (x : ℝ) := (M.map (fun d ↦ d.primary x)).sum
def echo (M : List Mode) (x : ℝ) := (M.map (fun d ↦ d.secondary x)).sum
def ports (G : List Gate) (x : ℝ) := (G.map (fun e ↦ e.value x)).sum
def charge (m : ℕ) := (m:ℝ)*(1.56027794204+1.5610178219)

def Leaf.price (L : Leaf) := (L.m:ℝ)*(2+1.56027794204*1.5610178219) + L.bids
def Leaf.f (L : Leaf) (x : ℝ) := charge L.m + pulse L.modes x + ports L.gates x
def Leaf.g (L : Leaf) (x : ℝ) := -(L.m:ℝ) + echo L.modes x

theorem den_pos : (0:ℝ) < den := by norm_num [den]

variable {p : Schedule} {Γ : Context} {P : List Slice}

theorem Gate.offer {e : Gate} (h : Supply p) (c : e.check = true) :
    Offer p Γ e.value 0 e.bid := by
  obtain ⟨l,u,b⟩ := of_decide_eq_true c
  have E := h.2 _ l u
  have a : 0 < Even.cut e.k := by
    have d : 0 < e.k := l
    unfold Even.cut
    positivity
  have d : Even.cut e.k ≤ 1 := by
    have z : (e.k:ℝ) ≤ 28 := by exact_mod_cast u
    unfold Even.cut
    linarith only [z]
  have z : 10*(e.bid:ℝ)^2 ≤ (e.k:ℝ)*e.u*e.v := by exact_mod_cast b
  apply (Offer.source (Γ := Γ) (.ends (u := e.u) (v := e.v) E a d
    (by positivity) (by positivity)) zero_le_one).convert
  · intro x; rw [one_mul]; rfl
  · intro x; rw [one_mul]; rfl
  rw [one_mul,← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  apply le_sqrt_of_sq_le
  unfold Even.cut
  linarith only [z]

theorem gates_offer (h : Supply p) (G : List Gate) (ok : G.all Gate.check = true) :
    Offer p Γ (ports G) 0 ((G.map Gate.bid).sum:ℕ) := by
  induction G with
  | nil =>
    apply Offer.zero.convert
    · intro x; simp [ports]
    · intro x; rfl
    simp
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    apply ((Gate.offer h ok.1).add (ih ok.2)).convert
    · intro x; simp [ports]
    · intro x; simp
    simp

theorem modes_offer (h : Supply p) (known : ∀ s ∈ P, s.atom ∈ Γ ∧ s.belt ∈ Γ)
    (M : List Mode) (ok : M.all (Mode.check P) = true) :
    Offer p Γ (pulse M) (echo M) (M.map Mode.bid).sum := by
  induction M with
  | nil =>
    apply Offer.zero.convert
    · intro x; simp [pulse]
    · intro x; simp [echo]
    simp
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    apply ((Mode.offer h known ok.1).add (ih ok.2)).convert
    · intro x; simp [pulse]
    · intro x; simp [echo]
    simp

variable {L : Leaf}

theorem Leaf.offer (h : Supply p) (known : ∀ s ∈ P, s.atom ∈ Γ ∧ s.belt ∈ Γ)
    (e : L.paid P = true) : Offer p Γ L.f L.g L.price := by
  rw [paid,Bool.and_eq_true,Bool.and_eq_true] at e
  have o := modes_offer h known L.modes e.1.1
  have v := gates_offer (Γ := Γ) h L.gates e.1.2
  have m := Offer.source (p := p) (Γ := Γ) .mass (w := (L.m:ℝ)) (by positivity)
  apply ((m.add o).add v).convert
  · intro x
    change (L.m:ℝ)*((1.56027794204+1.5610178219)*1) + _ + _ = _
    rw [mul_one]; rfl
  · intro x
    change (L.m:ℝ)*(-1) + echo L.modes x + (0:ℝ) = _
    rw [add_zero,mul_neg_one]; rfl
  simp only [price,bids,Int.cast_add,Int.cast_natCast,add_assoc,le_refl]

theorem Leaf.funded (e : L.paid P = true) :
    (L.l:ℝ) ≤ 0 ∧ (L.r:ℝ) ≤ 0 ∧
    (den:ℝ)/2 ≤ L.price + √2.43677664*L.l + 0.43677664*L.r := by
  rw [paid,Bool.and_eq_true] at e
  obtain ⟨l,r,c⟩ := of_decide_eq_true e.2
  have t : (L.l:ℝ) ≤ 0 := by exact_mod_cast l
  have z : (den:ℝ)*10^21 ≤ 2*((2*10^21+156027794204*15610178219)*(L.m:ℝ) +
      10^21*(L.bids:ℝ) + 15610178219*10^11*(L.l:ℝ)+43677664*10^13*(L.r:ℝ)) := by
    unfold budget at c
    exact_mod_cast c
  refine ⟨t,by exact_mod_cast r,?_⟩
  have s : √(2.43677664:ℝ) ≤ 1.5610178219 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold price
  linarith only [z,mul_le_mul_of_nonpos_right s t]

def divide (a : Rows p Γ) : Rows p Γ :=
  { a with
    w := fun i ↦ a.w i / den
    pos := fun i ↦ div_nonneg (a.pos i) den_pos.le }

theorem divide_rhs (a : Rows p Γ) : (divide a).rhs = a.rhs / den := by
  unfold Rows.rhs
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div _ _ _

theorem Leaf.linear (s : Supply p) (known : ∀ d ∈ P, d.atom ∈ Γ ∧ d.belt ∈ Γ)
    (e : L.paid P = true)
    (f₁ : ∀ x ∈ Icc (0:ℝ) 1, (L.l:ℝ) ≤ (den:ℝ)*(left 0.1).val x - L.f x)
    (f₂ : ∀ x ∈ Icc (0:ℝ) 1, (L.r:ℝ) ≤ -L.g x) :
    Linear p Γ (left 0.1) 0 0.5 := by
  obtain ⟨a,u,v,w⟩ := Leaf.offer s known e (Rows.empty p Γ)
  obtain ⟨l,r,h⟩ := Leaf.funded e
  rw [Rows.empty_rhs,add_zero] at u
  have i := den_pos
  apply Linear.of_bounds (divide a) (div_nonpos_of_nonpos_of_nonneg l i.le)
    (div_nonpos_of_nonpos_of_nonneg r i.le)
  · rw [divide_rhs,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,le_div_iff₀ i]
    linarith only [h,u]
  · intro x hx
    have z := v (left 0.1) x
    rw [Rows.empty_left,Rows.diff₁] at z
    have j : ∑ k, (divide a).w k * ((divide a).F k).val x =
        (∑ k, a.w k * (a.F k).val x) / den := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div _ _ _
    rw [Rows.diff₁,j,le_sub_iff_add_le,← add_div,div_le_iff₀ i]
    linarith only [z,f₁ x hx]
  intro x hx
  have z := w 0 x
  rw [Rows.empty_right,Rows.diff₂] at z
  have j : ∑ k, (divide a).w k * ((divide a).G k).val x =
      (∑ k, a.w k * (a.G k).val x) / den := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div _ _ _
  rw [Rows.diff₂,j,le_sub_iff_add_le,← add_div,div_le_iff₀ i]
  change _ ≤ (0:ℝ)*_
  linarith only [z,f₂ x hx]

end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Leaf.linear
#print axioms Leaf.offer
#print axioms Leaf.funded
#print axioms Leaf.linear
