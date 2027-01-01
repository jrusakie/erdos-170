module

public import Ruler170.TreeAngles
public import Ruler170.TreeLinear

/-!
# Valid ways to strengthen a description or close it

Bounds on squared moduli are constraints on the second measure's
cosine moments with a fixed offset. The initial interval may be enlarged.
An inconsistency can be used only in the branch where it is derived.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

inductive Step (p : Schedule) (Γ : Context) : Fact → Prop
  | linear {f g b} (h : Linear p Γ f g b) : Step p Γ (.row f g b)
  | initial {t l h} (f : t ∈ p.freqs) (a : 0 < t)
      (lo : l ≤ Harmonic.base t) (hi : Harmonic.cap t ≤ h) :
      Step p Γ (.band t l h)
  | increase {t l h l' b} (f : t ∈ p.freqs)
      (e : Fact.band t l h ∈ Γ) (u : Fact.row 0 (wave t) b ∈ Γ)
      (lo : l' ≤ max l (box t+b)) : Step p Γ (.band t l' h)
  | decrease {t l h h' b} (f : t ∈ p.freqs)
      (e : Fact.band t l h ∈ Γ) (u : Fact.row 0 (-wave t) b ∈ Γ)
      (hi : min h (box t-b) ≤ h') : Step p Γ (.band t l h')
  | enlarge {t l h l' h'} (e : Fact.band t l h ∈ Γ) (lo : l' ≤ l) (hi : h ≤ h') :
      Step p Γ (.band t l' h')
  | circle (t : ℝ) : Step p Γ (.arc t 0 π)
  | shift {t} (A B : Arc) (a : A.atom t ∈ Γ) (cover : ∀ x, A.Contains x → B.Fits x) :
      Step p Γ (B.atom t)

inductive Inconsistent (Γ : Context) : Prop
  | interval {t l h} (e : Fact.band t l h ∈ Γ) (a : h < l) : Inconsistent Γ
  | budget {b} (e : Fact.row 0 massOne b ∈ Γ) (a : 0.43677664 < b) : Inconsistent Γ
  | strict {b} (e : Fact.row 0 0 b ∈ Γ) (a : 0 < b) : Inconsistent Γ
  | opposite {f g b c} (u : Fact.row f g b ∈ Γ) (v : Fact.row (-f) (-g) c ∈ Γ)
      (e : 0 < b+c) : Inconsistent Γ
  | projection {t} (q : Projection Γ t) (a : q.scale < q.z) : Inconsistent Γ

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p : Schedule} {Γ : Context}

theorem Step.sound {a : Fact} (m : Frame p μ ν) (H : Assumptions μ ν Γ)
    (X : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (Y : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1)
    (u : Step p Γ a) : a.Holds μ ν := by
  cases u with
  | linear h => exact h.sound m H X Y
  | initial f a lo hi =>
    have E := (m.tone _ f).2 a
    exact ⟨lo.trans E.1,E.2.trans hi⟩
  | increase f e u lo =>
    have E := H _ u
    rw [Fact.Holds,map_zero,zero_add,wave_eval] at E
    have B := H _ e
    rw [Fact.Holds,mem_Icc] at B
    refine ⟨lo.trans (max_le B.1 ?_),B.2⟩
    rw [(m.tone _ f).1]
    exact add_le_add_right E _
  | decrease f e u hi =>
    have E := H _ u
    rw [Fact.Holds,map_zero,zero_add,map_neg,wave_eval] at E
    have B := H _ e
    rw [Fact.Holds,mem_Icc] at B
    refine ⟨B.1,(le_min B.2 ?_).trans hi⟩
    rw [(m.tone _ f).1]
    linarith only [E]
  | enlarge e lo hi =>
    have B := H _ e
    rw [Fact.Holds,mem_Icc] at B
    exact ⟨lo.trans B.1,B.2.trans hi⟩
  | circle t =>
    obtain ⟨x,h,P⟩ := polar (re μ t) (im μ t)
    exact ⟨x,P,by rw [sub_zero,abs_le]; exact ⟨h.1.le,h.2⟩⟩
  | shift A B a cover =>
    obtain ⟨x,t,h⟩ := H _ a
    exact Arc.move t (cover x h)

theorem Inconsistent.false_of (m : Frame p μ ν) (H : Assumptions μ ν Γ)
    (u : Inconsistent Γ) : False := by
  cases u with
  | interval e a =>
    have E := H _ e
    rw [Fact.Holds,mem_Icc] at E
    exact (not_le_of_gt a) (E.1.trans E.2)
  | budget e a =>
    have E := H _ e
    rw [Fact.Holds,map_zero,zero_add,massOne_eval] at E
    exact (not_le_of_gt a) (E.trans m.mass.2.1)
  | strict e a =>
    have E := H _ e
    rw [Fact.Holds,map_zero,map_zero,add_zero] at E
    exact (not_le_of_gt a) E
  | opposite u v e =>
    have U := H _ u
    have V := H _ v
    rw [Fact.Holds] at U
    rw [Fact.Holds,map_neg,map_neg] at V
    linarith only [U,V,e]
  | @projection t q a =>
    obtain ⟨x,_,f⟩ := polar (re μ t) (im μ t)
    exact q.impossible a x (q.allowed H f)

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Step.sound
#print axioms Ruler170.Branches.Trees.Inconsistent.false_of
