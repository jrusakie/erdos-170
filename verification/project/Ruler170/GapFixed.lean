module

public import Ruler170.GapQuadratic

/-! Las pruebas del primer tramo sólo conciernen a tres pares fijos de funciones. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

def fixedD (y : ℝ) := (D (basis y)).val
def fixedR (y : ℝ) := (R (basis y)).val

def Three : Prop :=
  Curves (fixedD (-0.004679)) (fixedR (-0.004679)) ∧
  Curves (mid fixedD (-0.004679) 0.006212) (mid fixedR (-0.004679) 0.006212) ∧
  Curves (fixedD 0.006212) (fixedR 0.006212)

theorem Three.all (a : Three) {u : Front} {A : Axes} {Z : Test}
    (d : Domain (exactSource A Z) u) : Curves (D u).val (R u).val := by
  obtain ⟨x,h,e⟩ := split_beta d.limits
  have z := Curves.combine a.1 a.2.1 a.2.2 h
  have f : fixedD = fun y ↦ (D (clear u y)).val := by
    funext y
    rw [fixedD,basis_eq d]
  have g : fixedR = fun y ↦ (R (clear u y)).val := by
    funext y
    rw [fixedR,basis_eq d]
  rw [f,g] at z
  rw [interpolate_D e,interpolate_R e]
  exact z

def Rest (u : Front) (k : Tilt) : Prop :=
  ∀ t ∈ Ioo (0.05:ℝ) u.b, u.γ*Translation.price t ≤ u.gapValue k t

theorem Three.rates (a : Three) {u : Front} {A : Axes} {Z : Test}
    (d : Domain (exactSource A Z) u) {k : Tilt} (p : Profiles k) (v : p.Even)
    (l : Scaled k u.V) (h : u.V ≤ 0.00001622) (b : Rest u k) : Rates u k := by
  intro t ht
  rcases le_or_gt t 0.05 with f|f
  · have j := a.all d
    exact short_rates d p v l h j.1 j.2 _ ⟨ht.1,f⟩
  rw [rebate,indicator_of_notMem (show t ∉ Ioo (0:ℝ) 0.02 from
    fun y ↦ by linarith only [f,y.2]),add_zero]
  exact b _ ⟨f,ht.2⟩

/-- La ley y la magnitud de la medida sólo entran una vez fijados los costes estáticos. -/
def Program : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k) (price : ℝ),
    p.Even ∧ Scaled k v ∧ LossCap p v price ∧ FixedCosts p ∧
    ∀ u, Domain (exactSource chosen exactPair.2) u → Extended u → u.V = v →
      Rest u k ∧ (Edges fun a ↦ LawBound (atBeta u a) p) ∧ Bill u p price

theorem Three.direct (a : Three) (h : Program) : DirectProgram := by
  intro v hv
  obtain ⟨k,p,c,e,g,l,m,j⟩ := h v hv
  refine ⟨k,p,c,e,g.light,l,m,?_⟩
  intro u d z r
  obtain ⟨b,w⟩ := j u d z r
  subst v
  exact ⟨a.rates d p e g hv.2 b,w⟩

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#print Gap.Three
#print Gap.Program
#check @Gap.Three.all
#check @Gap.Three.rates
#check @Gap.Three.direct
#print axioms Gap.Three.all
#print axioms Gap.Three.rates
#print axioms Gap.Three.direct
