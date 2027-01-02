module

public import Ruler170.RapidTrial
public import Ruler170.FocusSelection

/-! El ensayo aceptado controla simultáneamente los dos residuos, la condición de borde y el momento. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

open Ruler170.Stationary Ruler170.Exact

namespace Offer

variable {p : Offer} {e : ℚ}

theorem point (h : p.accept e = true) :
    DualPoint p.u p.grid.front p.G p.Q e := by
  simp only [accept,fitsBox,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b,c,d⟩,w⟩,m⟩,v⟩,t⟩,r⟩,s⟩ := h
  have A : (p.grid.front:ℝ) ∈ axis := by
    rw [axis,mem_Icc]
    constructor
    · simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr a
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr b
  have g : Piece p.grid.front p.G := (Grid.bounded m (by norm_num)).1
  obtain ⟨q,hq⟩ := Grid.bounded v (by norm_num)
  refine ⟨⟨A,?_,g,Grid.close w,?_,?_⟩,q,?_,?_,?_⟩
  · simpa only [Rat.cast_ofScientific,Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr c
  · rw [edge_val A]
    exact_mod_cast d
  · intro x hx
    rw [← primary A hx]
    exact Chart.bound r (p.grid.limits hx)
  · simpa only [Q,Rat.cast_ofScientific] using hq
  · intro x hx
    rw [← transpose A hx g q]
    exact Chart.bound s (p.grid.limits hx)
  rw [defect,← moment A]
  exact_mod_cast t

theorem error (h : p.accept e = true) :
    |(p.massQ:ℝ) - Short.answer| ≤ 46000000*(e:ℝ)^2 := by
  obtain ⟨a,b,f,w,s,m⟩ := Short.selected
  have H := (point h).near_root Enclose.verified_residuals.narrow.toTables.arc s
  rw [m,price (point h).loc,abs_sub_comm]
  exact H.2.2

def dyadic (n : ℕ) (u : ℚ) : ℚ :=
  (⌊(2:ℚ)^(n+2)*u⌋:ℚ) / 2^(n+2)

def certify (n : ℕ) (e : ℚ) (p : Offer) : Option ℚ :=
  if p.accept e then
    let m := p.massQ
    let y := dyadic n m
    if |y-m| + 46000000*e^2 < (1/2:ℚ)^n then some y else none
  else none

theorem certified {n : ℕ} {y : ℚ} (h : certify n e p = some y) :
    |(y:ℝ)-Short.answer| < (1/2:ℝ)^n := by
  unfold certify at h
  split at h
  · next a =>
    dsimp only at h
    split at h
    · next q =>
      have u := Option.some.inj h
      rw [u] at q
      refine lt_of_le_of_lt (abs_sub_le (y:ℝ) (p.massQ:ℝ) Short.answer)
        (lt_of_le_of_lt (add_le_add le_rfl (error a)) ?_)
      have Q := (Rat.cast_lt (K := ℝ)).mpr q
      push_cast at Q
      exact Q
    contradiction
  contradiction

end Offer

abbrev Proposal := ℕ → ℚ × Offer

/-- La propuesta sólo influye en el coste. La rama de reserva se evalúa únicamente
si el certificado falla o si ya basta la tabla inicial. -/
def fast (gen : Proposal) (n : ℕ) : ℚ :=
  if n ≤ 140 then Short.value n else
    let (e,p) := gen n
    match Offer.certify n e p with
    | some y => y
    | none => Short.value n

theorem fast_error (gen : Proposal) (n : ℕ) :
    |(fast gen n:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  rw [fast]
  split
  · exact Short.value_error _
  dsimp only
  cases h : Offer.certify n (gen n).1 (gen n).2 with
  | none => exact Short.value_error _
  | some y => exact Offer.certified h

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Offer.error
#print axioms Ruler170.Rapid.Offer.certified
#print axioms Ruler170.Rapid.fast_error
