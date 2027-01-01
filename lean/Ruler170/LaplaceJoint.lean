module

public import Ruler170.LaplaceSplitFour

/-! Ofertas que conservan el precio conjunto de una medida y su exceso. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

noncomputable section

def Joint (μ : Measure ℝ) [IsFiniteMeasure μ] (A B : Panel) (r : ℝ) : Prop :=
  ∃ x y : ℝ, Quote μ A x ∧ Quote (fold μ) B y ∧ x+y ≤ r

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b d e : Panel} {u v : ℝ}

theorem Quote.left_mass (w : ℤ) :
    Quote μ (leftCode w) ((w:ℝ)*μ.real (Ico 0 0.1)) := by
  refine ⟨(w:ℝ) • left 0.1,Minor.window w,?_⟩
  rw [map_smul,smul_eq_mul,left_eval]

theorem Quote.joint (q : Quote μ a u) (r : Quote (fold μ) b v) :
    Joint μ a b (u+v) := ⟨_,_,q,r,le_rfl⟩

namespace Joint

theorem add (h : Joint μ a b u) (k : Joint μ d e v) :
    Joint μ (plus a d) (plus b e) (u+v) := by
  obtain ⟨x,y,p,q,r⟩ := h
  obtain ⟨z,t,g,m,n⟩ := k
  exact ⟨_,_,p.add g,q.add m,by linarith only [r,n]⟩

theorem quote (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {path : List Slice} {L : Leaf} {k : ℤ} (l : Known μ path)
    (test : L.issue library.read path k a b = true) (h : Joint μ a b u) : (k:ℝ) ≤ u := by
  obtain ⟨_,_,p,q,r⟩ := h
  exact (quoted_on hf hc l test p q).trans r

theorem of_offer (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {Γ : Context} (ctx : Assumptions μ (fold μ) Γ)
    {f g : Test} (o : Offer chart Γ f.val g.val u)
    (p : Minor a (fun x ↦ -f.val x)) (q : Minor b (fun x ↦ -g.val x)) :
    Joint μ a b (-u) := by
  obtain ⟨d,h,l,r⟩ := o (Rows.empty chart Γ)
  have pay : Linear chart Γ f g u := by
    refine Linear.of_bounds d (le_refl 0) (le_refl 0) ?_ ?_ ?_
    · simpa only [Rows.empty_rhs,mul_zero,add_zero] using h
    · intro x _
      rw [l,Rows.empty_left,sub_self]
    intro x _
    rw [r,Rows.empty_right,sub_self]
  have i := pay.sound (frame _ hf hc) ctx (mem_ae_iff.mpr hf.1) (supported hf)
  refine ⟨action μ (-f),action (fold μ) (-g),⟨-f,p,le_rfl⟩,⟨-g,q,le_rfl⟩,?_⟩
  rw [map_neg,map_neg,← neg_add]
  exact neg_le_neg i

end Joint
end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @Joint.of_offer
#print axioms Quote.left_mass
#print axioms Joint.quote
#print axioms Joint.of_offer
