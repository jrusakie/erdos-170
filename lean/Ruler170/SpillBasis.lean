module

public import Ruler170.SpillLaw

/-! Una sola solución para los dos precios del exceso y el precio sin ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary

/-- Se ignoran aquí la ley y las magnitudes de la medida competidora. -/
def basisOf {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g)
    (β : ℝ) : Front :=
  ⟨a,b,h,g,S.1.piece,P.piece,S.extension,S.answerY P,0,β,0,0,0,inferInstance⟩

theorem basis_exists : ∃ f : ℝ → Front,
    ∀ {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w) (P : Variation a b h g),
      f = basisOf S P := by
  have E := Enclose.verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  refine ⟨basisOf S P,?_⟩
  intro a' b' h' w' g' S' P'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := E.arc.unique S S'
  obtain rfl := (E.variation S.1).unique P P'
  rfl

def basis : ℝ → Front := basis_exists.choose

def clear (u : Front) (β : ℝ) : Front :=
  {u with A := 0, β := β, γ := 0, V := 0, law := 0, finite := inferInstance}

theorem basis_eq {u : Front} {A : Axes} {Z : Test}
    (d : Domain (exactSource A Z) u) (β : ℝ) : basis β = clear u β := by
  obtain ⟨w,S⟩ := d.stationary
  rw [basis,basis_exists.choose_spec S d.variation]
  have P := d.variation
  rw [exactSource_eq A Z S P] at d
  unfold basisOf clear
  rw [d.first,d.second]
  rfl

variable {k : Tilt} (p : Profiles k)

def StaticPrices : Prop :=
  Edges fun a ↦ BaseBound (basis a) p ∧ Close (basis a) p ∧ Far (basis a) p

theorem check_basis {u : Front} {A : Axes} {Z : Test}
    (d : Domain (exactSource A Z) u) (s : Light k)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t))
    (h : StaticPrices p) (e : Edges fun a ↦ LawBound (atBeta u a) p) : Checks u p chosen := by
  simp only [StaticPrices,Edges,basis_eq d] at h
  exact check_edges d s env
    ⟨low_of_separate (atBeta u _) p h.1.1 e.1,low_of_separate (atBeta u _) p h.2.1 e.2⟩
    ⟨h.1.2,h.2.2⟩

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @basis_exists
#check @basis_eq
#check @check_basis
#print axioms basis_exists
#print axioms basis_eq
#print axioms check_basis
