module

public import Ruler170.Pointwise

/-!
# Perturbing an inverse on bounded Borel functions

The equation is imposed at every point of the interval. The ambient functions
are zero outside it. Completeness is supplied by the pointwise box theorem.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

abbrev Action := (ℝ → ℝ) → ℝ → ℝ

structure Regular (s : ℝ) (A : Action) : Prop where
  meas : ∀ f, Piece s f → Measurable (A f)
  sub : ∀ f g, Piece s f → Piece s g → ∀ t ∈ Icc s 1, A (f-g) t = A f t - A g t

structure Resolvent (s : ℝ) (A : Action) (R : ℝ) : Prop where
  onto : ∀ F : ℝ → ℝ, Measurable F → (∃ B : ℝ, ∀ t ∈ Icc s 1, |F t| ≤ B) →
    ∃ v, Piece s v ∧ ∀ t ∈ Icc s 1, A v t = F t
  norm : ∀ v, Piece s v → ∀ E : ℝ, 0 ≤ E →
    (∀ t ∈ Icc s 1, |A v t| ≤ E) → ∀ t, |v t| ≤ R*E

def Nearby (s : ℝ) (A B : Action) (d : ℝ) : Prop :=
  ∀ f, Piece s f → ∀ r : ℝ, 0 ≤ r → (∀ t, |f t| ≤ r) →
  ∀ t ∈ Icc s 1, |A f t - B f t| ≤ d*r

theorem Piece.supremum {s : ℝ} {f : ℝ → ℝ} (p : Piece s f) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ t, |f t| ≤ r) ∧ ∀ b : ℝ, (∀ t, |f t| ≤ b) → r ≤ b := by
  obtain ⟨K,hK⟩ := p.bdd
  have hb : BddAbove (range (fun t ↦ |f t|)) := ⟨K,forall_mem_range.mpr hK⟩
  have h (t : ℝ) : |f t| ≤ ⨆ x, |f x| := le_ciSup hb t
  exact ⟨_,(abs_nonneg _).trans (h 0),h,fun _ e ↦ ciSup_le e⟩

namespace Resolvent

variable {s d Q R : ℝ} {A B : Action}

/-- Q controls the unperturbed inverse. Only a residual estimate is
required for the new operator. -/
theorem move (b : Resolvent s B Q) (aa : Regular s A) (bb : Regular s B)
    (close : Nearby s A B d) (hd : 0 ≤ d) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (small : Q*d < 1) (budget : Q*(1+d*R) ≤ R) : Resolvent s A R := by
  constructor
  · intro F hF bound
    obtain ⟨C,hC⟩ := bound
    let r := R * |C|
    have pos : 0 ≤ r := mul_nonneg hr (abs_nonneg _)
    let T := fun (_ : ℝ) (f : ℝ → ℝ) (y : ℝ) (g : ℝ → ℝ) ↦
      y = 0 ∧ ∀ t ∈ Icc s 1, B g t = F t - (A f t - B f t)
    have output (x : ℝ) (f : ℝ → ℝ) (u : Box s r x f) :
        ∃ y g, Box s r y g ∧ T x f y g := by
      let F' := fun t ↦ F t - (A f t - B f t)
      have hm : Measurable F' := hF.sub ((aa.meas _ u.piece).sub (bb.meas _ u.piece))
      have hc (t : ℝ) (ht : t ∈ Icc s 1) : |F' t| ≤ |C|+d*r :=
        (abs_sub _ _).trans (add_le_add ((hC t ht).trans (le_abs_self _))
          (close _ u.piece r pos u.func _ ht))
      obtain ⟨g,hg,e⟩ := b.onto F' hm ⟨_,hc⟩
      refine ⟨0,g,⟨hg,by simpa using pos,fun t ↦ ?_⟩,rfl,e⟩
      have hh := b.norm g hg (|C|+d*r) (by positivity)
        (fun z hz ↦ (e z hz).symm ▸ hc z hz) t
      calc
        _ ≤ _ := hh
        _ = Q * (1+d*R) * |C| := by dsimp [r]; ring
        _ ≤ r := mul_le_mul_of_nonneg_right budget (abs_nonneg _)
    obtain ⟨x,f,hf,⟨_,he⟩,_⟩ := Box.solve s r pos T output (Q*d)
      (mul_nonneg hq hd) small (by
        intro x f x' f' y g y' g' u u' v v' e e' z hz _ h
        have h1 := e.1
        have h2 := e'.1
        refine ⟨by rw [h1,h2,sub_self,abs_zero]; positivity,?_⟩
        have he (t : ℝ) (ht : t ∈ Icc s 1) : |B (g-g') t| ≤ d*z := by
          have hc := close _ (u.piece.sub u'.piece) z hz h t ht
          rw [aa.sub _ _ u.piece u'.piece _ ht,bb.sub _ _ u.piece u'.piece _ ht] at hc
          rw [bb.sub _ _ v.piece v'.piece _ ht,e.2 t ht,e'.2 t ht]
          rw [show F t - (A f t - B f t) - (F t - (A f' t - B f' t)) =
            -((A f t - A f' t) - (B f t - B f' t)) by ring,abs_neg]
          exact hc
        intro t
        rw [mul_assoc]
        exact b.norm _ (v.piece.sub v'.piece) _ (mul_nonneg hd hz) he t)
    exact ⟨f,hf.piece,fun t ht ↦ by linarith only [he t ht]⟩
  · intro f hf E hE he
    obtain ⟨r,hr',h,least⟩ := hf.supremum
    have hc (t : ℝ) (ht : t ∈ Icc s 1) : |B f t| ≤ E+d*r := by
      have c := close _ hf r hr' h _ ht
      calc
        _ = |A f t - (A f t - B f t)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (he _ ht) c)
    have u := least _ (b.norm f hf (E+d*r) (by positivity) hc)
    have a : r ≤ R*E := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr small)
      linarith only [u,mul_le_mul_of_nonneg_right budget hE]
    exact fun t ↦ (h t).trans a

end Resolvent
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Resolvent.move
