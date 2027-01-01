module

public import Ruler170.LaplaceRows

/-!
# Reuse of the kernel-checked Fourier offers for signed objectives

The row threshold may now be negative. Both sides of the comparison can
carry extra columns, including a damped transform of the folded excess.
-/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel CosInt Ruler170.Branches.Trees.Even

def Leaf.credit (L : Leaf) (P : List Slice) (b : ℤ) := L.modes.all (Mode.check P) &&
  L.gates.all Gate.check && decide (L.l ≤ 0 ∧ L.r ≤ 0 ∧ b*10^21 ≤ L.budget)

def Leaf.smoothCode (L : Leaf) (T : ℕ → Column) : Word :=
  (Word.const (-L.floor₁)).sub (.collect (Mode.primaryCode T) L.modes)

def portCode (G : List Gate) : Panel := fun p ↦
  Word.scale (-(S:ℤ)) (.collect (Gate.code p) G)

def Leaf.issue (L : Leaf) (T : ℕ → Column) (P : List Slice) (b : ℤ) (A B : Panel) :=
  L.credit P b &&
  accepts (plus (plus (flatPanel (L.smoothCode T)) (portCode L.gates)) A) &&
  accepts (plus (flatPanel (L.backCode T)) B)

noncomputable section

theorem ports_minor (G : List Gate) : Minor (portCode G) (fun x ↦ -ports G x) := by
  apply Minor.of_steps
    (l := fun p j ↦ -(S:ℤ) * (G.map (fun e ↦ e.offset p j)).sum)
  · intro p
    apply Word.Rep.scale
    apply Word.rep_collect (g := fun e : Gate ↦ e.offset p)
    intro e _
    exact (Word.rep_initial _ _).add (Word.rep_final _ _)
  intro x j h p
  have E (e : Gate) : e.offset p (j+p) = e.tax j := by simp [Gate.offset,Gate.tax]
  simp only [E,Int.cast_mul,Int.cast_neg,Int.cast_natCast,neg_mul,mul_neg,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (ports_major G h) pos.le

namespace Leaf

variable {T : ℕ → Column} {P : List Slice} {L : Leaf} {k : ℤ}
    (a : ready T) (u : L.modes.all (Mode.check P) = true)

include u
private theorem small_tone {m : Mode} (h : m ∈ L.modes) : m.s.k ≤ 40 := by
  have e := List.all_eq_true.mp u _ h
  simp only [Mode.check,Mode.allowed,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.1.1.2.1

include a
theorem smooth_minor : Minor (flatPanel (L.smoothCode T))
    (fun x ↦ -(L.l:ℝ)-charge L.m-pulse L.modes x) := by
  have c : Cost (fun x ↦ -(L.l:ℝ)-charge L.m-pulse L.modes x)
      (slopeCost (K L.modes)*(1/200)^2/8) := by
    intro j ij x y hx hy e
    have t := cost_of_bend (pulse_bend u) j ij x y hx hy e
    linear_combination t + (-(L.l:ℝ)-charge L.m)*e
  apply Minor.of_nodes (l := fun j ↦ -L.floor₁ - sum₁ L.modes j) c
  · apply (Word.rep_const _).sub
    apply Word.rep_collect (g := Mode.one)
    intro m hm
    have t := small_tone u hm
    exact ((a.cosine t).scale m.x).add ((a.sine t).scale m.y)
  intro j hj
  rw [floor₁,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_add,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,bend_cost,charge_cost]
  linarith only [(samples u hj).1]

theorem back_minor : Minor (flatPanel (L.backCode T))
    (fun x ↦ -(L.r:ℝ)-L.g x) := by
  have c : Cost (fun x ↦ -(L.r:ℝ)-L.g x)
      (slopeCost (J L.modes)*(1/200)^2/8) := by
    intro j ij x y hx hy e
    have t := cost_of_bend (echo_bend L.modes) j ij x y hx hy e
    unfold g
    linear_combination t + (-(L.r:ℝ)+L.m)*e
  apply Minor.of_nodes (l := fun j ↦ -L.floor₂ - sum₂ L.modes j) c
  · apply (Word.rep_const _).sub
    apply Word.rep_collect (g := Mode.two)
    intro m hm
    exact (a.score (small_tone u hm)).scale m.c
  intro j hj
  rw [floor₂,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_sub,Int.cast_natCast,bend_cost,g]
  linarith only [(samples u hj).2]

omit u a
variable {p : Schedule} {Γ : Context} {F G : Test} {A B : Panel}

theorem credit_offer (s : Supply p) (h : ∀ d ∈ P, d.atom ∈ Γ ∧ d.belt ∈ Γ)
    (e : L.credit P k = true) : Offer p Γ L.f L.g L.price := by
  rw [credit,Bool.and_eq_true,Bool.and_eq_true] at e
  have o := modes_offer s h L.modes e.1.1
  have v := gates_offer (Γ := Γ) s L.gates e.1.2
  have m := Offer.source (p := p) (Γ := Γ) .mass (w := (L.m:ℝ)) (by positivity)
  apply ((m.add o).add v).convert
  · intro x
    change (L.m:ℝ)*((1.56027794204+1.5610178219)*1) + _ + _ = _
    rw [mul_one]; rfl
  · intro x
    change (L.m:ℝ)*(-1) + echo L.modes x + (0:ℝ) = _
    rw [add_zero,mul_neg_one]; rfl
  simp only [price,bids,Int.cast_add,Int.cast_natCast,add_assoc,le_refl]

theorem credit_bound (e : L.credit P k = true) :
    (L.l:ℝ) ≤ 0 ∧ (L.r:ℝ) ≤ 0 ∧
    (k:ℝ) ≤ L.price + √2.43677664*L.l + 0.43677664*L.r := by
  rw [credit,Bool.and_eq_true] at e
  obtain ⟨l,r,c⟩ := of_decide_eq_true e.2
  have t : (L.l:ℝ) ≤ 0 := by exact_mod_cast l
  have z : (k:ℝ)*10^21 ≤ (2*10^21+156027794204*15610178219)*(L.m:ℝ) +
      10^21*(L.bids:ℝ) + 15610178219*10^11*(L.l:ℝ)+43677664*10^13*(L.r:ℝ) := by
    unfold budget at c
    exact_mod_cast c
  refine ⟨t,by exact_mod_cast r,?_⟩
  have s : √(2.43677664:ℝ) ≤ 1.5610178219 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold price
  linarith only [z,mul_le_mul_of_nonpos_right s t]

include a in
theorem issued (s : Supply p) (h : ∀ d ∈ P, d.atom ∈ Γ ∧ d.belt ∈ Γ)
    (e : L.issue T P k A B = true) (d : Minor A F.val) (w : Minor B G.val) :
    Linear p Γ F G (k:ℝ) := by
  rw [issue,Bool.and_eq_true,Bool.and_eq_true] at e
  have q := e.1.1
  obtain ⟨a₀,h₀,h₁,h₂⟩ := credit_offer s h q (Rows.empty p Γ)
  obtain ⟨l,r,o⟩ := credit_bound q
  rw [Rows.empty_rhs,add_zero] at h₀
  rw [credit,Bool.and_eq_true,Bool.and_eq_true] at q
  have i := (((smooth_minor a q.1.1).add (ports_minor L.gates)).add d).nonneg e.1.2
  have j := ((back_minor a q.1.1).add w).nonneg e.2
  apply Linear.of_bounds a₀ l r (by linarith only [h₀,o])
  · intro x hx
    rw [h₁,Rows.empty_left,f]
    linarith only [i x hx]
  intro x hx
  rw [h₂,Rows.empty_right]
  linarith only [j x hx]

end Leaf
end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Leaf.issued
#print axioms Leaf.smooth_minor
#print axioms Leaf.back_minor
#print axioms Leaf.issued
