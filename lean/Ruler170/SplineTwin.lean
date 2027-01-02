module

public import Ruler170.SplinePay

/-! Coste de dos objetivos para una misma medida y su exceso. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

noncomputable section

def Twin (μ : Measure ℝ) [IsFiniteMeasure μ] (A B : Track) (k : ℝ) : Prop :=
  ∃ F G : Test, A.Under F.val ∧ B.Under G.val ∧ action μ F + action (fold μ) G ≤ k

namespace Twin
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b d e : Track} {u v : ℝ}

theorem add (h : Twin μ a b u) (k : Twin μ d e v) :
    Twin μ (a.add d) (b.add e) (u+v) := by
  obtain ⟨f,g,p,q,r⟩ := h
  obtain ⟨F,G,x,y,z⟩ := k
  refine ⟨f+F,g+G,p.add x,q.add y,?_⟩
  rw [map_add,map_add]
  linarith only [r,z]

theorem mono (h : Twin μ a b u) (z : u ≤ v) : Twin μ a b v := by
  obtain ⟨f,g,p,q,r⟩ := h
  exact ⟨f,g,p,q,r.trans z⟩

theorem on_left {f : Test} (h : a.Under f.val) (k : action μ f ≤ u) :
    Twin μ a nilTrack u := by
  exact ⟨f,0,h,nil_under,by simpa only [map_zero,add_zero]⟩

theorem zero : Twin μ nilTrack nilTrack 0 :=
  on_left (f := 0) nil_under (by rw [map_zero])

variable (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf hc
theorem of_offer {Γ : Context} (ctx : Assumptions μ (fold μ) Γ)
    {f g : Test} (o : Offer chart Γ f.val g.val u)
    (p : a.Under (fun x ↦ -f.val x)) (q : b.Under (fun x ↦ -g.val x)) :
    Twin μ a b (-u) := by
  obtain ⟨d,h,l,r⟩ := o (Rows.empty chart Γ)
  have pay : Linear chart Γ f g u := by
    refine Linear.of_bounds d (le_refl 0) (le_refl 0) ?_ ?_ ?_
    · simpa only [Rows.empty_rhs,mul_zero,add_zero] using h
    · intro x _
      rw [l,Rows.empty_left,sub_self]
    intro x _
    rw [r,Rows.empty_right,sub_self]
  have i := pay.sound (frame _ hf hc) ctx (mem_ae_iff.mpr hf.1) (supported hf)
  refine ⟨-f,-g,p,q,?_⟩
  rw [map_neg,map_neg,← neg_add]
  exact neg_le_neg i

theorem charge {L : Leaf} {k : ℤ} {P : List Slice} {n : ℕ}
    (l : Known μ P) (h : Twin μ a b u) (c : issue L P k a b n = true) : (k:ℝ) ≤ u := by
  let Γ : Context := P.flatMap (fun x ↦ [x.atom,x.belt])
  have ctx : Assumptions μ (fold μ) Γ := by
    intro w hw
    obtain ⟨t,ht,htw⟩ := List.mem_flatMap.mp hw
    simp at htw
    rcases htw with rfl|rfl
    · exact (l t ht).1
    exact (l t ht).2
  have sub : ∀ t ∈ P, t.atom ∈ Γ ∧ t.belt ∈ Γ := by
    intro t ht
    constructor <;> exact List.mem_flatMap.mpr ⟨t,ht,by simp⟩
  obtain ⟨f,g,m,p,q⟩ := h
  have z := issued (F := f) (G := g) sub c m p
  exact (z.sound (frame _ hf hc) ctx (mem_ae_iff.mpr hf.1) (supported hf)).trans q

end Twin
end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Twin.charge
#print axioms Twin.add
#print axioms Twin.of_offer
#print axioms Twin.charge
