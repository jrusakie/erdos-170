module

import Ruler170.FocusQuestion

/-!
Independent specifications, written before checking the new terminal modules.
The at-sign prevents insertion of arguments at the references under test.
This file is separate from the proof and imports the solved question.
-/

open Filter MeasureTheory Real Set
open scoped Topology
open Ruler170 Ruler170.Exact Ruler170.Reduction Ruler170.Stationary
open Ruler170.Rapid.Construct
noncomputable section
namespace RouteTypes

abbrev LimitAt (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Erdos170.F n : ℝ) / Real.sqrt n) atTop (𝓝 x)

abbrev QuestionAt (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (Question.F n : ℝ) / Real.sqrt n) atTop (𝓝 x)

abbrev Lower (c : ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ → c ≤ μ.real (Icc 0 1)

abbrev Approximates (c : ℝ) : Prop :=
  ∀ n : ℕ, |(calculate n : ℝ) - c| < (1/2:ℝ)^n

abbrev Output : Prop :=
  ∀ {n : ℕ} {s : String} {y : ℚ}, Portable.Codec.evaluate n s = some y →
    0 < (y.den:ℤ) ∧ |(y.num:ℝ)/y.den-Short.answer| < (1/2:ℝ)^n

abbrev Full : Prop :=
  LimitAt Short.answer ∧
  (∀ c, Value c ↔ c = Short.answer) ∧
  (∃ a b h w, Solution a b h w ∧ Short.answer = a + (∫ t in Icc b 1, h t) ∧
    IsFiniteMeasure (Profile.measure a h) ∧ SparseRulers.Feasible (Profile.measure a h) ∧
    (Profile.measure a h).real (Icc 0 1) = Short.answer ∧
    Profile.measure a h ≠ reflect (Profile.measure a h) ∧
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → SparseRulers.Feasible μ →
      Short.answer ≤ μ.real (Icc 0 1) ∧
      (μ.real (Icc 0 1) = Short.answer ↔
        μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h))) ∧
  (∀ n : ℕ, Short.answer * √((n:ℝ)+1) + 1/exp 1 < (Erdos170.F n:ℝ)+1 ∧
    ⌊Short.answer * √((n:ℝ)+1) + 1/exp 1⌋₊ ≤ Erdos170.F n) ∧
  (∀ n, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
  (∀ n s, |(Short.withFallback n s:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
  |(Rapid.amount:ℝ) - Short.answer| ≤ 4.14e-75 ∧
  (∀ n, checkTape n (tape n) = some (approximation n) ∧
    |(approximation n:ℝ) - Short.answer| < (1/2:ℝ)^n) ∧
  Approximates Short.answer ∧ (∀ c, LimitAt c ↔ Approximates c)

-- closed Ruler170.Focus.Lite.Path.Cover.complete
example : Focus.Lite.Closed Focus.Lite.initPage :=
  @Ruler170.Focus.Lite.Path.Cover.complete

-- closed Erdos170.erdos170.restricted_profile
example : ∃ a b h w, Solution a b h w ∧ Short.answer = mass a h ∧
    IsFiniteMeasure (Profile.measure a h) ∧ SparseRulers.Feasible (Profile.measure a h) ∧
    (Profile.measure a h).real (Icc 0 1) = Short.answer :=
  @Erdos170.erdos170.restricted_profile

-- closed Erdos170.erdos170.restricted_minimum
example : IsLeast SparseRulers.Reference.feasibleMasses Short.answer :=
  @Erdos170.erdos170.restricted_minimum

-- closed Erdos170.erdos170.restricted_constant
example : SparseRulers.Reference.rulerConstant = Short.answer :=
  @Erdos170.erdos170.restricted_constant

-- closed Erdos170.erdos170.restricted_limit
example : LimitAt Short.answer :=
  @Erdos170.erdos170.restricted_limit

-- closed Ruler170.Question.erdos170
example : QuestionAt Question.erdos170.answer :=
  @Ruler170.Question.erdos170

-- closed Erdos170.erdos170.integral_limit
example : ∃ a b h w, Solution a b h w ∧
    (∀ a' b' h' w', Solution a' b' h' w' → a' = a ∧ b' = b ∧ h' = h ∧ w' = w) ∧
    LimitAt (a + ∫ t in Icc b 1, h t) :=
  @Erdos170.erdos170.integral_limit

-- closed Erdos170.erdos170.determination
example : Full :=
  @Erdos170.erdos170.determination

-- closed Erdos170.erdos170.restricted_value
example : Erdos170.erdos170.answer = Short.answer :=
  @Erdos170.erdos170.restricted_value

-- closed Ruler170.Rapid.Construct.data_size
example : ∃ C : ℕ, ∀ n : ℕ,
    let L := C*(n+1)^2
    let T := trials n
    T.order ≤ L ∧ T.g.length ≤ Footprint.capacity L ∧ T.q.length ≤ Footprint.capacity L ∧
    2^depth T.order ≤ 64*(2*L+1)^2 ∧
    (tape n).length ≤ 8 + (L+2)*(Footprint.capacity L+Footprint.capacity L) :=
  @Ruler170.Rapid.Construct.data_size

-- closed Ruler170.Rapid.Construct.search_grid
example : ∃ J : ℕ, 0 < J ∧ ∀ n : ℕ,
    let k := precision n
    let D := Footprint.resolution (2*k)
    let T := trials n
    D ≤ 2^(150+2*(2*k)) ∧ T.s.den ∣ D ∧
    ∀ c ∈ T.g ++ T.q, c.cut.x.den ∣ J*D :=
  @Ruler170.Rapid.Construct.search_grid

-- closed Ruler170.Contact.minimum
example : IsLeast Contact.costs Short.answer :=
  @Ruler170.Contact.minimum

-- closed Ruler170.Contact.unique
example : ∃! h : ℝ → ℝ, Contact.Shape h ∧ Contact.cost h = Short.answer :=
  @Ruler170.Contact.unique

-- theorem Ruler170.Question.coverage_eq
example : Question.PerfectRuler = Erdos170.PerfectRuler :=
  @Ruler170.Question.coverage_eq

-- theorem Ruler170.Question.domains_eq
example : Question.PerfectRulersLengthN = Erdos170.PerfectRulersLengthN :=
  @Ruler170.Question.domains_eq

-- theorem Ruler170.Question.minimum_eq
example : Question.F = Erdos170.F :=
  @Ruler170.Question.minimum_eq

-- theorem Ruler170.Question.at_zero
example : Question.F 0 = 1 :=
  @Ruler170.Question.at_zero

-- theorem Ruler170.Question.value_slot
example : ∀ x, QuestionAt x ↔ Value x :=
  @Ruler170.Question.value_slot

-- theorem Ruler170.Question.rational_slot
example : ∀ x, QuestionAt x ↔ Approximates x :=
  @Ruler170.Question.rational_slot

-- theorem Ruler170.Question.contact_slot
example : ∀ x, QuestionAt x ↔ IsLeast Contact.costs x :=
  @Ruler170.Question.contact_slot

-- theorem Ruler170.Contact.lower
example : ∀ {g : ℝ → ℝ}, Contact.Shape g → Short.answer ≤ Contact.cost g :=
  @Ruler170.Contact.lower

-- theorem Ruler170.Contact.identifies
example : ∀ {a b : ℝ} {h w g : ℝ → ℝ}, Solution a b h w →
    Contact.Shape g → (Contact.cost g = Short.answer ↔ g = h) :=
  @Ruler170.Contact.identifies

-- theorem Ruler170.Contact.characterization
example : ∀ x, LimitAt x ↔ IsLeast Contact.costs x :=
  @Ruler170.Contact.characterization

-- theorem Ruler170.Contact.Shape.feasible
example : ∀ {f : ℝ → ℝ}, Contact.Shape f → SparseRulers.Feasible (Profile.measure (f 1)⁻¹ f) :=
  @Ruler170.Contact.Shape.feasible

-- theorem Ruler170.Contact.injective
example : ∀ {f g : ℝ → ℝ}, Contact.Shape f → Contact.Shape g →
    Profile.measure (f 1)⁻¹ f = Profile.measure (g 1)⁻¹ g → f = g :=
  @Ruler170.Contact.injective

-- theorem Erdos170.erdos170.restricted_lower
example : Lower Short.answer :=
  @id (False → Lower Short.answer) (fun _ => @Erdos170.erdos170.restricted_lower)

-- theorem Erdos170.erdos170.restricted_iff
example : ∀ c, LimitAt c ↔ Value c :=
  @Erdos170.erdos170.restricted_iff

-- theorem Erdos170.erdos170.restricted_equality
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], SparseRulers.Feasible μ →
    (μ.real (Icc 0 1) = Short.answer ↔ μ = Profile.measure a h ∨ μ = reflect (Profile.measure a h)) :=
  @Erdos170.erdos170.restricted_equality

-- theorem Erdos170.erdos170.distinct_profiles
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    Profile.measure a h ≠ reflect (Profile.measure a h) :=
  @Erdos170.erdos170.distinct_profiles

-- theorem Erdos170.erdos170.minimizers
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    {μ : Measure ℝ | IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
        μ.real (Icc 0 1) = Short.answer} =
      {Profile.measure a h, reflect (Profile.measure a h)} :=
  @Erdos170.erdos170.minimizers

-- theorem Erdos170.erdos170.strict_finite
example : ∀ n : ℕ, Short.answer * √((n:ℝ)+1) + 1/exp 1 < (Erdos170.F n:ℝ)+1 :=
  @Erdos170.erdos170.strict_finite

-- theorem Erdos170.erdos170.finite_floor
example : ∀ n : ℕ, ⌊Short.answer * √((n:ℝ)+1) + 1/exp 1⌋₊ ≤ Erdos170.F n :=
  @Erdos170.erdos170.finite_floor

-- theorem Erdos170.erdos170.lower_by_rigidity
example : Lower Short.answer :=
  True.intro

-- theorem Erdos170.erdos170.mirror_counterexample
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ SparseRulers.Feasible μ ∧
      μ.real (Icc 0 1) = Short.answer ∧ μ ≠ Profile.measure a h :=
  @Erdos170.erdos170.mirror_counterexample

-- theorem Erdos170.erdos170.no_increase
example : ∀ {c : ℝ}, Short.answer < c → ¬ Lower c :=
  @Erdos170.erdos170.no_increase

-- theorem Erdos170.erdos170.checked_output
example : Output :=
  @Erdos170.erdos170.checked_output

-- theorem Erdos170.erdos170.effective_limit
example : ∀ c, LimitAt c ↔ Approximates c :=
  @Erdos170.erdos170.effective_limit

-- theorem Ruler170.Exact.Short.selected
example : Value Short.answer :=
  @Ruler170.Exact.Short.selected

-- theorem Ruler170.Exact.Short.value_iff
example : ∀ c, Value c ↔ c = Short.answer :=
  @Ruler170.Exact.Short.value_iff

-- theorem Ruler170.Exact.Short.solution_mass
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    mass a h = Short.answer :=
  @Ruler170.Exact.Short.solution_mass

-- theorem Ruler170.Exact.Short.integral_value
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    Short.answer = a + ∫ t in Icc b 1, h t :=
  @Ruler170.Exact.Short.integral_value

-- theorem Ruler170.Exact.Short.square_cut
example : Short.answer^2 < 2.43677664 :=
  @Ruler170.Exact.Short.square_cut

-- theorem Ruler170.Exact.Short.value_error
example : ∀ n : ℕ, |(Short.value n:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Exact.Short.value_error

-- theorem Ruler170.Exact.Short.withFallback_error
example : ∀ n : ℕ, ∀ s, |(Short.withFallback n s:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Exact.Short.withFallback_error

-- theorem Ruler170.Portable.Codec.equivalent
example : ∀ n s, Portable.Codec.evaluate n s = Rapid.Codec.evaluate n s :=
  @Ruler170.Portable.Codec.equivalent

-- theorem Ruler170.Portable.Codec.returned
example : Output :=
  @Ruler170.Portable.Codec.returned

-- theorem Ruler170.Rapid.Construct.trials_error
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    ∀ n : ℕ,
    let T := trials n
    let δ := (Rapid.tolerance n:ℝ)/200
    b ≤ T.s ∧ (T.s:ℝ)-b ≤ δ ∧ |(T.u:ℝ)-a| ≤ δ ∧
    (∀ x, |T.g.val x - h x| ≤ δ) ∧
    (∀ x ∈ Icc (T.s:ℝ) 1, |T.q.val x - w x| ≤ δ) :=
  @Ruler170.Rapid.Construct.trials_error

-- theorem Ruler170.Rapid.Construct.proposal_matches
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w →
    ∀ n : ℕ, Rapid.Control.Matches (proposal n) a b h w ((Rapid.tolerance n:ℝ)/200) :=
  @Ruler170.Rapid.Construct.proposal_matches

-- theorem Ruler170.Rapid.Construct.accepted
example : ∀ n : ℕ, Rapid.Control.Layout (proposal n) (trials n).order ∧
    Rapid.verify n (proposal n) = some (approximation n) ∧
    |(approximation n:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Rapid.Construct.accepted

-- theorem Ruler170.Rapid.Construct.read_proposal
example : ∀ n : ℕ, Rapid.Codec.read (tape n) = some (proposal n) :=
  @Ruler170.Rapid.Construct.read_proposal

-- theorem Ruler170.Rapid.Construct.check_sound
example : ∀ {n : ℕ} {l : List ℤ} {y : ℚ}, checkTape n l = some y →
    |(y:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Rapid.Construct.check_sound

-- theorem Ruler170.Rapid.Construct.check_complete
example : ∀ n, checkTape n (tape n) = some (approximation n) :=
  @Ruler170.Rapid.Construct.check_complete

-- theorem Ruler170.Rapid.Construct.num_den
example : ∀ n : ℕ, 0 < ((approximation n).den:ℤ) ∧
    |((approximation n).num:ℝ)/(approximation n).den - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Rapid.Construct.num_den

-- theorem Ruler170.Rapid.Construct.calculate_error
example : Approximates Short.answer :=
  @Ruler170.Rapid.Construct.calculate_error

-- theorem Ruler170.Rapid.Construct.value_iff_error
example : ∀ c, Value c ↔ Approximates c :=
  @Ruler170.Rapid.Construct.value_iff_error

-- theorem Ruler170.Rapid.amount_error
example : |(Rapid.amount:ℝ) - Short.answer| ≤ 4.14e-75 :=
  @Ruler170.Rapid.amount_error

-- theorem Ruler170.Rapid.amount_bits
example : ∀ {n : ℕ}, n ≤ 247 → |(Rapid.amount:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Rapid.amount_bits

-- def Ruler170.Question.PerfectRuler
example : ℕ → Finset ℕ → Prop :=
  @Ruler170.Question.PerfectRuler

-- def Ruler170.Question.PerfectRulersLengthN
example : ℕ → Finset (Finset ℕ) :=
  @Ruler170.Question.PerfectRulersLengthN

-- def Ruler170.Question.TrivialRuler
example : ℕ → Finset ℕ :=
  @Ruler170.Question.TrivialRuler

-- def Ruler170.Question.F
example : ℕ → ℕ :=
  @Ruler170.Question.F

-- def Ruler170.Question.erdos170.answer
example : ℝ :=
  @Ruler170.Question.erdos170.answer

-- def Ruler170.phi
example : (ℝ → ℝ) → ℝ → ℝ :=
  @Ruler170.phi

-- def Ruler170.Contact.Shape
example : (ℝ → ℝ) → Prop :=
  @Ruler170.Contact.Shape

-- def Ruler170.Contact.cost
example : (ℝ → ℝ) → ℝ :=
  @Ruler170.Contact.cost

-- def Ruler170.Contact.costs
example : Set ℝ :=
  @Ruler170.Contact.costs

-- def Ruler170.Stationary.axis
example : Set ℝ :=
  @Ruler170.Stationary.axis

-- def Ruler170.Stationary.model
example : ℝ → ℝ :=
  @Ruler170.Stationary.model

-- def Ruler170.Stationary.quintic
example : ℝ → ℝ :=
  @Ruler170.Stationary.quintic

-- def Ruler170.Stationary.defect
example : (ℝ → ℝ) → (ℝ → ℝ) → ℝ :=
  @Ruler170.Stationary.defect

-- def Ruler170.Stationary.Solution
example : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
  @Ruler170.Stationary.Solution

-- def Ruler170.Stationary.Value
example : ℝ → Prop :=
  @Ruler170.Stationary.Value

-- def Ruler170.Stationary.mass
example : ℝ → (ℝ → ℝ) → ℝ :=
  @Ruler170.Stationary.mass

-- def Ruler170.Exact.Short.answer
example : ℝ :=
  @Ruler170.Exact.Short.answer

-- def Ruler170.Exact.Short.seed
example : Exact.Curve :=
  @Ruler170.Exact.Short.seed

-- def Ruler170.Exact.Short.input
example : List Short.Panel :=
  @Ruler170.Exact.Short.input

-- def Ruler170.Exact.Short.term
example : ℕ → ℚ :=
  @Ruler170.Exact.Short.term

-- def Ruler170.Exact.Short.bit
example : ℕ → ℤ :=
  @Ruler170.Exact.Short.bit

-- def Ruler170.Exact.Short.entry
example : ℕ → ℤ :=
  @Ruler170.Exact.Short.entry

-- def Ruler170.Exact.Short.value
example : ℕ → ℚ :=
  @Ruler170.Exact.Short.value

-- def Ruler170.Exact.Short.withFallback
example : ℕ → String → ℚ :=
  @Ruler170.Exact.Short.withFallback

-- def Ruler170.Rapid.amount
example : ℚ :=
  @Ruler170.Rapid.amount

-- def Ruler170.Rapid.verify
example : ℕ → Rapid.Offer → Option ℚ :=
  @Ruler170.Rapid.verify

-- def Ruler170.Rapid.Construct.trials
example : ℕ → TrialData :=
  @Ruler170.Rapid.Construct.trials

-- def Ruler170.Rapid.Construct.proposal
example : ℕ → Rapid.Offer :=
  @Ruler170.Rapid.Construct.proposal

-- def Ruler170.Rapid.Construct.tape
example : ℕ → List ℤ :=
  @Ruler170.Rapid.Construct.tape

-- def Ruler170.Rapid.Construct.checkTape
example : ℕ → List ℤ → Option ℚ :=
  @Ruler170.Rapid.Construct.checkTape

-- def Ruler170.Rapid.Construct.calculate
example : ℕ → ℚ :=
  @Ruler170.Rapid.Construct.calculate

-- def Ruler170.Rapid.Construct.approximation
example : ℕ → ℚ :=
  @Ruler170.Rapid.Construct.approximation

-- def Ruler170.Portable.Codec.evaluate
example : ℕ → String → Option ℚ :=
  @Ruler170.Portable.Codec.evaluate

-- def SparseRulers.Feasible
example : Measure ℝ → Prop :=
  @SparseRulers.Feasible

-- theorem Ruler170.Rapid.Construct.once_eq
example : ∀ n : ℕ, once n = trials n :=
  @Ruler170.Rapid.Construct.once_eq

-- theorem Ruler170.Rapid.Construct.header_bounds
example : ∀ {L : ℕ} {a m b s z d : ℤ} {r : List ℤ},
    headerFits L (a::m::b::s::z::d::r) = true →
    0 ≤ m ∧ m.toNat ≤ L ∧ 0 ≤ d ∧ 2^d.toNat ≤ 64*(2*L+1)^2 :=
  @Ruler170.Rapid.Construct.header_bounds

-- theorem Ruler170.Rapid.Construct.guarded_accept
example : ∀ {n : ℕ} {l : List ℤ} {y : ℚ}, guarded n l = some y →
    headerFits l.length (unpad l) = true ∧ checkTape n (unpad l) = some y :=
  @Ruler170.Rapid.Construct.guarded_accept

-- theorem Ruler170.Rapid.Construct.guarded_sound
example : ∀ {n : ℕ} {l : List ℤ} {y : ℚ}, guarded n l = some y →
    |(y:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  @Ruler170.Rapid.Construct.guarded_sound

-- theorem Ruler170.Rapid.Construct.guarded_complete
example : ∀ n : ℕ, guarded n (Rapid.Construct.padded n) = some (approximation n) :=
  @Ruler170.Rapid.Construct.guarded_complete

-- theorem Ruler170.Rapid.Construct.padded_size
example : ∃ C : ℕ, ∀ n : ℕ,
    let L := C*(n+1)^2
    (Rapid.Construct.padded n).length ≤ L + (8 + (L+2)*(Footprint.capacity L+Footprint.capacity L)) :=
  @Ruler170.Rapid.Construct.padded_size

-- def Ruler170.Rapid.Construct.once
example : ℕ → TrialData :=
  @Ruler170.Rapid.Construct.once

-- def Ruler170.Rapid.Construct.guarded
example : ℕ → List ℤ → Option ℚ :=
  @Ruler170.Rapid.Construct.guarded

-- def Ruler170.Rapid.Construct.padded
example : ℕ → List ℤ :=
  @Ruler170.Rapid.Construct.padded

-- theorem Ruler170.Contact.Shape.continuous
example : ∀ {f : ℝ → ℝ}, Contact.Shape f → ContinuousOn f (Icc (0:ℝ) 1) :=
  @Ruler170.Contact.Shape.continuous

-- theorem Ruler170.Contact.Shape.upper
example : ∀ {f : ℝ → ℝ}, Contact.Shape f → SparseRulers.Reference.rulerConstant ≤ Contact.cost f :=
  @Ruler170.Contact.Shape.upper

-- theorem Ruler170.Contact.attained
example : ∀ {a b : ℝ} {h w : ℝ → ℝ}, Solution a b h w → Contact.Shape h ∧ Contact.cost h = Short.answer :=
  @Ruler170.Contact.attained

-- closed Ruler170.Contact.family
example : ∃ F : ↥Stationary.axis → ℝ → ℝ, (∀ s, Contact.Shape (F s)) ∧ StrictMono (fun s ↦ F s 1) :=
  @Ruler170.Contact.family

-- closed Ruler170.Contact.many
example : ∃ f g : ℝ → ℝ, Contact.Shape f ∧ Contact.Shape g ∧ f 1 < g 1 :=
  @Ruler170.Contact.many

-- closed Ruler170.Exact.Short.expansion_certificate
example : (∀ n, -1 ≤ Short.bit n ∧ Short.bit n ≤ 1) ∧
    HasSum (fun n ↦ (Short.term n:ℝ)) (Short.answer - 2) ∧
    Summable (fun n ↦ |(Short.term n:ℝ)|) ∧
    ∀ n : ℕ, |2 + ∑ i ∈ Finset.range n, (Short.term i:ℝ) - Short.answer| <
      (2147483649 / 4294967296) / 2^n :=
  @Ruler170.Exact.Short.expansion_certificate

-- theorem Ruler170.Question.series_slot
example : ∀ x, QuestionAt x ↔ HasSum (fun i ↦ (Short.term i:ℝ)) (x-2) :=
  @Ruler170.Question.series_slot

-- theorem Ruler170.Question.witness_slot
example : ∀ x, QuestionAt x ↔
    ∀ n : ℕ, ∃ l : List ℤ, ∃ y : ℚ, guarded n l = some y ∧ |(y:ℝ) - x| < (1/2:ℝ)^n :=
  @Ruler170.Question.witness_slot

-- closed Ruler170.Rapid.Construct.search_probes
example : ∃ J B : ℕ, 0 < J ∧ ∀ j : ℕ,
    let c := Exact.center system Short.seed j
    let d := Footprint.resolution (j+1)
    let k := 40+2*j
    d ≤ 2^(150+2*(j+1)) ∧ ∀ s : ℚ, s = c - Exact.radius j/3 ∨ s = c + Exact.radius j/3 →
      s.den ∣ d ∧ Footprint.Probe (J*d) (B*(k+8+1)) s k :=
  @Ruler170.Rapid.Construct.search_probes

-- closed Ruler170.Rapid.Construct.final_stages
example : ∃ J B : ℕ, 0 < J ∧ ∀ k : ℕ,
    let d := Footprint.resolution (2*k)
    let s := right k
    let L := B*(k+8+1)
    Footprint.Probe (J*d) L s k ∧ ∀ j : ℕ,
      Footprint.Small (J*d) (L*(j+1)) (iterateQ dualSystem s (primal k) j) :=
  @Ruler170.Rapid.Construct.final_stages

-- def Ruler170.Rapid.Construct.Footprint.Small
example : ℕ → ℕ → Curve → Prop :=
  @Ruler170.Rapid.Construct.Footprint.Small

-- def Ruler170.Rapid.Construct.Footprint.Probe
example : ℕ → ℕ → ℚ → ℕ → Prop :=
  @Ruler170.Rapid.Construct.Footprint.Probe

#eval IO.println "EXPECTED PASS 112"
end RouteTypes
