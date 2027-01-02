module

public import Ruler170.FilterDiagonal

/-! Equivalencia exacta entre el contacto en dos variables y su restricción diagonal. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Filtration
open Wide.Kink




def Diagonal (n : Pair) (C E : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) 0.1, kernel n 0 0 - kernel n 0 z ≤ C/2*z^2 + E*z

theorem contact_iff {n : Pair} (s : ∀ i, Shape (n i)) {C E : ℝ} (p : 0 ≤ C) (q : 0 ≤ E) :
    Law.Contact (kernel n 0) C E ↔ Diagonal n C E := by
  constructor
  · intro j z h
    have e : z/2 ∈ Icc (0:ℝ) 0.05 :=
      ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have H := j _ e _ e
    rw [sub_self,add_halves] at H
    linarith only [H]
  intro j x h y k
  have a := h.1
  have b := k.1
  apply le_of_sq_le_sq _ (by positivity)
  have f (u : ℝ) (r : u ∈ Icc (0:ℝ) 0.05) :=
    j (2*u) ⟨by linarith only [r.1],by linarith only [r.2]⟩
  have e := (kernel_schwarz s x y).trans
    (mul_le_mul (f x h) (f y k) (sub_nonneg.mpr (kernel_top s _)) (by positivity))
  linarith only [e,sq_nonneg (E*(x-y))]

def Safe (n : Pair) (v : ℝ) : Prop :=
  v ≤ 3.36e-9 ∨ (∃ C E, 0 ≤ C ∧ 0 ≤ E ∧ Diagonal n C E ∧
    C*v^2 + E*v*√(2*v) ≤ 0.000041 ∧ kernel n 0 0*v^2 ≤ 8.1e-9)

theorem Valid.ready {n : Pair} (s : Valid n) {v : ℝ} (h : Safe n v) :
    Law.Ready s.filter v := by
  rcases h with j|⟨C,E,p,q,d,g,r⟩
  · exact Or.inl j
  exact Or.inr ⟨_,C,E,_,s.density,(contact_iff s.shape p q).mpr d,q,kernel_top s.shape,g,r⟩

structure Row (n : Pair) (v : ℝ) : Prop extends Valid n where
  two_le : dispersion n ≤ (if Reserve.short v then 12.2 else 11.4)*v
  four_le : fourth n ≤ 0.008*v
  lightCost : Prices n
  fourier : Leakage n v
  jump : Safe n v

def Family : Prop := ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ n : Pair, Row n v

theorem filters (h : Family) : Reserve.Filters := by
  intro v hv
  obtain ⟨n,s⟩ := h v hv
  obtain ⟨a,b⟩ := s.light s.lightCost
  exact ⟨s.filter,s.profiles,s.budget s.two_le s.four_le,s.even,
    s.loss hv.1.le s.fourier,s.ready s.jump,a,b⟩

end Filtration

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Filtration.contact_iff
#check @Filtration.Valid.ready
#check @Filtration.filters
#print axioms Filtration.contact_iff
#print axioms Filtration.Valid.ready
#print axioms Filtration.filters
