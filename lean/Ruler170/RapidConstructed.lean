module

public import Ruler170.RapidMakeOffer
public import Ruler170.FocusSelection

/-!
# An offer constructed from the precision alone

The exact equations are used in the proof of acceptance and never queried
by the algorithm. The proof transfers the two uniform errors at the endpoints
with the same convention as the integer reader.
-/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Construct
open Stationary Exact Control

def proposal (n : ℕ) : Offer := (trials n).built

theorem proposal_matches {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (n : ℕ) :
    Matches (proposal n) a b h w ((tolerance n:ℝ)/200) := by
  let T := trials n
  obtain ⟨l,r,u,f,q⟩ := trials_error S n
  have k : (T.s:ℝ) < 1 := lt_of_le_of_lt (axis_bounds (right_axis (precision n))).2 (by norm_num)
  have incl : Icc (T.s:ℝ) 1 ⊆ Icc b 1 := Icc_subset_Icc_left l
  have e : (tolerance n:ℝ)/200 ≤ 0.000001 := by
    rw [tol]
    linarith only [tol_small n]
  change Matches T.built a b h w _
  refine ⟨by rwa [T.front],by rwa [T.front],e,u,?_,?_⟩
  · intro x hx
    rw [T.front] at hx
    rw [T.primary hx]
    exact trace_bound _ k (S.1.cont.mono incl) (fun t _ ↦ f t) hx
  intro x hx
  rw [T.front] at hx
  rw [T.adjoint hx]
  exact trace_bound _ k ((Adjoint.cont S.1 S.2.1).mono incl) q hx

def approximation (n : ℕ) : ℚ := Offer.dyadic n (proposal n).massQ

theorem accepted (n : ℕ) :
    Layout (proposal n) (trials n).order ∧
    verify n (proposal n) = some (approximation n) ∧
    |(approximation n:ℝ) - Short.answer| < (1/2:ℝ)^n := by
  obtain ⟨a,b,h,w,S,_⟩ := Short.selected
  exact ⟨(trials n).layout,
    (proposal_matches S n).accepts S (trials n).layout (by linarith)⟩

theorem num_den (n : ℕ) :
    0 < ((approximation n).den:ℤ) ∧
    |((approximation n).num:ℝ)/(approximation n).den - Short.answer| < (1/2:ℝ)^n := by
  have H := (accepted n).2.2
  rw [Rat.cast_def] at H
  exact ⟨by exact_mod_cast (approximation n).den_pos,H⟩

end Ruler170.Rapid.Construct
open Ruler170.Rapid.Construct
#check @proposal_matches
#check @accepted
#check @num_den
#print axioms proposal
#print axioms approximation
#print axioms proposal_matches
#print axioms accepted
#print axioms num_den
