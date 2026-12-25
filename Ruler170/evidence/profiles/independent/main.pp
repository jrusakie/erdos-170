theorem Erdos170.erdos170 :
  Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
    (nhds Erdos170.erdos170.answer) :=
  _

def Erdos170.erdos170.answer : Real := Ruler170.value

theorem Erdos170.erdos170.effective (n : Nat) :
  LT.lt (abs (HSub.hSub (HDiv.hDiv (Nat.cast (Ruler170.numerator n)) (HPow.hPow (OfNat.ofNat 2) n)) Erdos170.erdos170.answer))
    (HDiv.hDiv (OfNat.ofNat 1) (HPow.hPow (OfNat.ofNat 2) n)) :=
  _

theorem Erdos170.erdos170.explicit :
  And
    (Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
      (nhds
        (HAdd.hAdd (OfNat.ofNat 2)
          (tsum
            (fun (i : Nat) => HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1))))
            (SummationFilter.unconditional Nat)))))
    (And
      (forall (i : Nat),
      And (LE.le (Neg.neg (OfNat.ofNat 1)) (Ruler170.Arithmetic.delta i)) (LE.le (Ruler170.Arithmetic.delta i) (OfNat.ofNat 1)))
      (And
        (Summable
          (fun (i : Nat) =>
          abs (HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1)))))
          (SummationFilter.unconditional Nat))
        (forall (n : Nat),
        LE.le
          (abs
            (HSub.hSub
              (HAdd.hAdd (OfNat.ofNat 2)
                (Finset.sum (Finset.range n)
                  (fun (i : Nat) =>
                  HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1))))))
              Erdos170.erdos170.answer)) (HDiv.hDiv (HDiv.hDiv (OfNat.ofNat 5) (OfNat.ofNat 8)) (HPow.hPow (OfNat.ofNat 2) n))))) :=
  _

theorem Erdos170.erdos170.existing_bounds :
  Exists
    (fun (x : Real) =>
    And (Membership.mem (Set.Icc Erdos170.lower_bound Erdos170.upper_bound) x)
      (Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop (nhds x))) :=
  _

def Ruler170.Arithmetic.delta (a._@._internal._hyg.0 : Nat) : Int :=
  HSub.hSub (Nat.cast (Ruler170.Arithmetic.u (HAdd.hAdd a._@._internal._hyg.0 (OfNat.ofNat 1))))
    (HMul.hMul (OfNat.ofNat 2) (Nat.cast (Ruler170.Arithmetic.u a._@._internal._hyg.0)))

def Ruler170.Arithmetic.tally (n : Nat) : Nat :=
  Finset.sum (Finset.range (HMul.hMul (OfNat.ofNat 3) n)) (fun (i : Nat) => Ruler170.Arithmetic.gate n (HAdd.hAdd i (OfNat.ofNat 1)))

theorem Erdos170.minimum_eq (N : Nat) : Eq (Erdos170.F N) (SparseRulers.Reference.F N) := _

theorem Erdos170.erdos170.polynomial_limit :
  Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
    (nhds
      (HDiv.hDiv (OfNat.ofNat 1)
        (Real.sqrt
          (HAdd.hAdd (SparseRulers.PolynomialFormula.coefficient (OfNat.ofNat 1))
            (tsum
              (fun (j : Nat) =>
              HSub.hSub (SparseRulers.PolynomialFormula.coefficient (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd j (OfNat.ofNat 1))))
                (SparseRulers.PolynomialFormula.coefficient (HPow.hPow (OfNat.ofNat 2) j))) (SummationFilter.unconditional Nat)))))) :=
  _

theorem Ruler170.Refinement.profile_bound :
  forall {m A B : Nat} {v : Nat → Nat},
  (forall (i : Nat), LE.le m i → Eq (v i) (OfNat.ofNat 0)) → LT.lt (OfNat.ofNat 0) m → LT.lt (OfNat.ofNat 0) B → (forall (i : Nat),
    LT.lt i m → (forall (e : Nat),
    LT.lt e (OfNat.ofNat 2) → LE.le B (HAdd.hAdd (Ruler170.Refinement.lag m v (HAdd.hAdd i e)) (HMul.hMul A (v i))))) →
  LE.le SparseRulers.Reference.rulerConstant
    (HDiv.hDiv (Nat.cast (Ruler170.Refinement.mass m A v)) (Real.sqrt (HMul.hMul (Nat.cast m) (Nat.cast B)))) :=
  _

theorem Ruler170.Unrestricted.exclusion :
  Not
    (Exists
      (fun (x : Real) =>
      And (LE.le (HDiv.hDiv (OfNat.ofNat 24421) (OfNat.ofNat 10000)) x)
        (Filter.Tendsto (fun (n : Nat) => HDiv.hDiv (HPow.hPow (Nat.cast (Ruler170.Unrestricted.D n)) (OfNat.ofNat 2)) (Nat.cast n))
          Filter.atTop (nhds x)))) :=
  _

def Ruler170.digit (a._@._internal._hyg.0 : Nat) : Int :=
  HSub.hSub (Nat.cast (Ruler170.numerator (HAdd.hAdd a._@._internal._hyg.0 (OfNat.ofNat 1))))
    (HMul.hMul (OfNat.ofNat 2) (Nat.cast (Ruler170.numerator a._@._internal._hyg.0)))

def Ruler170.numerator (n : Nat) : Nat := HDiv.hDiv (HAdd.hAdd (Ruler170.cut (Ruler170.scale n)) (OfNat.ofNat 24)) (OfNat.ofNat 48)

theorem Erdos170.profiles (μ : MeasureTheory.FiniteMeasure Real) :
  Iff (SparseRulers.Feasible (MeasureTheory.FiniteMeasure.toMeasure μ))
    (Exists
      (fun (A : Nat → Finset Nat) =>
      And (forall (n : Nat), Membership.mem (Erdos170.PerfectRulersLengthN n) (A n))
        (Filter.Tendsto (fun (n : Nat) => SparseRulers.Profiles.empirical n (A n)) Filter.atTop (nhds μ)))) :=
  _

theorem Erdos170.optimal_shapes (μ : MeasureTheory.FiniteMeasure Real) :
  Iff
    (And (SparseRulers.Feasible (MeasureTheory.FiniteMeasure.toMeasure μ))
      (Eq (NNReal.toReal (MeasureTheory.FiniteMeasure.mass μ)) Erdos170.erdos170.answer))
    (Exists
      (fun (A : Nat → Finset Nat) =>
      And (forall (n : Nat), Membership.mem (Erdos170.PerfectRulersLengthN n) (A n))
        (And (Filter.Tendsto (fun (n : Nat) => SparseRulers.Profiles.empirical n (A n)) Filter.atTop (nhds μ))
          (Filter.Tendsto
            (fun (n : Nat) => HDiv.hDiv (HSub.hSub (Nat.cast (Finset.card (A n))) (Nat.cast (Erdos170.F n))) (Real.sqrt (Nat.cast n)))
            Filter.atTop (nhds (OfNat.ofNat 0)))))) :=
  _

theorem Erdos170.via_profiles :
  Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
    (nhds (InfSet.sInf SparseRulers.Reference.feasibleMasses)) :=
  _

theorem Ruler170.Example.counterexample :
  Exists
    (fun (A : Nat → Finset Nat) =>
    And (forall (n : Nat), Membership.mem (Erdos170.PerfectRulersLengthN n) (A n))
      (And (Filter.Tendsto (fun (n : Nat) => SparseRulers.Profiles.empirical n (A n)) Filter.atTop (nhds Ruler170.Example.law))
        (And
          (Filter.Tendsto (fun (n : Nat) => HDiv.hDiv (HPow.hPow (Nat.cast (Finset.card (A n))) (OfNat.ofNat 2)) (Nat.cast n)) Filter.atTop
            (nhds (HDiv.hDiv (OfNat.ofNat 100026821798281) (OfNat.ofNat 40960000000000))))
          (forall (θ : Real),
          Ruler170.Example.BestAngle θ → (let p : Real := HDiv.hDiv (HMul.hMul (OfNat.ofNat 2) Real.pi) θ;
          And
            (Filter.Eventually
              (fun (n : Nat) =>
              LE.le (HPow.hPow (Nat.cast (Finset.card (A n))) (OfNat.ofNat 2))
                (HMul.hMul
                  (HAdd.hAdd (HSub.hSub (OfNat.ofNat 2) (HDiv.hDiv (HMul.hMul (OfNat.ofNat 2) (Real.sin θ)) θ))
                    (HDiv.hDiv (OfNat.ofNat 77) (OfNat.ofNat 10000))) (Nat.cast n))) Filter.atTop)
            (And
              (Filter.Tendsto
                (fun (n : Nat) =>
                MeasureTheory.ProbabilityMeasure.map (MeasureTheory.FiniteMeasure.normalize (SparseRulers.Profiles.empirical n (A n)))
                  (DFunLike.coe (Ruler170.Example.wind p))) Filter.atTop
                (nhds
                  (MeasureTheory.ProbabilityMeasure.map (MeasureTheory.FiniteMeasure.normalize Ruler170.Example.law)
                    (DFunLike.coe (Ruler170.Example.wind p)))))
              (Exists
                (fun (σ : MeasureTheory.Measure (AddCircle p)) =>
                And (Eq (HAdd.hAdd σ (Ruler170.Example.reference p)) (Ruler170.Pairs.diff (Ruler170.Example.pushed p)))
                  (forall (ρ : MeasureTheory.Measure (AddCircle p)),
                  LE.le ρ (Ruler170.Example.pushed p) → Ne (Ruler170.Pairs.diff ρ) σ))))))))) :=
  _

theorem Ruler170.Example.no_split :
  forall {θ : Real},
  Ruler170.Example.BestAngle θ → (forall (η : MeasureTheory.Measure Real)
    [inst._@.Profiles.Fourier.561755610._hygCtx._hyg.11 : MeasureTheory.IsProbabilityMeasure η] (r : Nat → Real),
  Not (Ruler170.Example.Split θ η r)) :=
  _

def Ruler170.Example.Split (θ : Real) (η : MeasureTheory.Measure Real) (g : Nat → Real) : Prop :=
  forall (k : Nat),
  LE.le (OfNat.ofNat 1) k → LE.le k (OfNat.ofNat 3) → And
    (Eq (HDiv.hDiv (Ruler170.Example.mode (HMul.hMul (Nat.cast k) θ)) Ruler170.Example.M)
      (HAdd.hAdd
        (HMul.hMul (HSub.hSub (OfNat.ofNat 1) Ruler170.Example.β)
          (MeasureTheory.integral η (fun (x : Real) => Real.cos (HMul.hMul (Nat.cast k) x)))) (HMul.hMul Ruler170.Example.β (g k))))
    (Eq (HPow.hPow (g k) (OfNat.ofNat 2)) (Ruler170.Example.residualMode (HMul.hMul (Nat.cast k) θ)))

theorem Ruler170.Example.no_three_modes.{u_1} :
  forall {G : Type u_1} [inst._@.Profiles.NoSigns.2212259452._hygCtx._hyg.3 : MeasurableSpace G] (η : MeasureTheory.Measure G)
    [inst._@.Profiles.NoSigns.2212259452._hygCtx._hyg.8 : MeasureTheory.IsFiniteMeasure η] (f : G → Real) {θ : Real},
  Ruler170.Example.BestAngle θ → Eq (MeasureTheory.Measure.real η Set.univ) Ruler170.Example.remainderMass → Measurable f →
  (forall (x : G), LE.le (abs (f x)) (OfNat.ofNat 1)) → LE.le
      (HSub.hSub (HPow.hPow (Ruler170.Example.mode θ) (OfNat.ofNat 2)) (HMul.hMul (OfNat.ofNat 2) (Real.sinc θ)))
      (HPow.hPow (HSub.hSub (Ruler170.Example.mode θ) (MeasureTheory.integral η (fun (a : G) => f a))) (OfNat.ofNat 2)) →
  LE.le
      (HSub.hSub (HPow.hPow (Ruler170.Example.mode (HMul.hMul (OfNat.ofNat 2) θ)) (OfNat.ofNat 2))
        (HMul.hMul (OfNat.ofNat 2) (Real.sinc (HMul.hMul (OfNat.ofNat 2) θ))))
      (HPow.hPow
        (HSub.hSub (Ruler170.Example.mode (HMul.hMul (OfNat.ofNat 2) θ))
          (MeasureTheory.integral η (fun (a : G) => Ruler170.Example.T₂ (f a)))) (OfNat.ofNat 2)) →
  LE.le
      (HSub.hSub (HPow.hPow (Ruler170.Example.mode (HMul.hMul (OfNat.ofNat 3) θ)) (OfNat.ofNat 2))
        (HMul.hMul (OfNat.ofNat 2) (Real.sinc (HMul.hMul (OfNat.ofNat 3) θ))))
      (HPow.hPow
        (HSub.hSub (Ruler170.Example.mode (HMul.hMul (OfNat.ofNat 3) θ))
          (MeasureTheory.integral η (fun (a : G) => Ruler170.Example.T₃ (f a)))) (OfNat.ofNat 2)) →
  False :=
  _

theorem Ruler170.Example.Rotation.row1 :
  Ruler170.Example.Rotation.checkRow (OfNat.ofNat 1) (OfNat.ofNat 256) (Neg.neg (OfNat.ofNat 2735141)) :=
  _

theorem Erdos170.finite_floor (N : Nat) :
  forall {t : Nat},
  LE.le (OfNat.ofNat 2) t → LE.le
    (HMul.hMul (HMul.hMul (HPow.hPow t (OfNat.ofNat 5)) (HPow.hPow (HSub.hSub t (OfNat.ofNat 1)) (OfNat.ofNat 3)))
      (HDiv.hDiv N (HSub.hSub (HPow.hPow t (OfNat.ofNat 3)) t)))
    (HMul.hMul (HPow.hPow (Erdos170.F N) (OfNat.ofNat 2)) (Ruler170.count t)) :=
  _

theorem Erdos170.direct_formula :
  And
    (Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
      (nhds
        (HAdd.hAdd (OfNat.ofNat 2)
          (tsum
            (fun (i : Nat) => HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1))))
            (SummationFilter.unconditional Nat)))))
    (And
      (forall (i : Nat),
      And (LE.le (Neg.neg (OfNat.ofNat 1)) (Ruler170.Arithmetic.delta i)) (LE.le (Ruler170.Arithmetic.delta i) (OfNat.ofNat 1)))
      (And
        (Summable
          (fun (i : Nat) =>
          abs (HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1)))))
          (SummationFilter.unconditional Nat))
        (forall (n : Nat),
        LE.le
          (abs
            (HSub.hSub
              (HAdd.hAdd (OfNat.ofNat 2)
                (Finset.sum (Finset.range n)
                  (fun (i : Nat) =>
                  HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1))))))
              (HAdd.hAdd (OfNat.ofNat 2)
                (tsum
                  (fun (i : Nat) =>
                  HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta i)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd i (OfNat.ofNat 1))))
                  (SummationFilter.unconditional Nat)))))
          (HDiv.hDiv (HDiv.hDiv (OfNat.ofNat 5) (OfNat.ofNat 8)) (HPow.hPow (OfNat.ofNat 2) n))))) :=
  _

theorem Erdos170.alternative :
  Filter.Tendsto (fun (N : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F N)) (Real.sqrt (Nat.cast N))) Filter.atTop
    (nhds Erdos170.erdos170.answer) :=
  _

theorem Ruler170.Example.first_small :
  forall {θ : Real},
  Ruler170.Example.BestAngle θ → LT.lt (Ruler170.Example.powerAt θ)
    (HPow.hPow (HDiv.hDiv (OfNat.ofNat 30) (OfNat.ofNat 1000)) (OfNat.ofNat 2)) :=
  _

def Ruler170.Example.possible (x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.22.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.42
    x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.23.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.45 :
    Real) :
  Prop :=
  LE.le
    (HPow.hPow
      (HAdd.hAdd x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.23.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.45
        (Real.sqrt
          (HSub.hSub
            (Ruler170.Example.powerAt
              x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.22.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.42)
            (HMul.hMul (OfNat.ofNat 2)
              (Real.sinc x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.22.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.42)))))
      (OfNat.ofNat 2))
    (Ruler170.Example.powerAt x._@.Mathlib.Basic.Real.Basic.2209939569._hygCtx.22.Mathlib.Basic.Real.Basic.2209939569._hygCtx._hyg.42)

theorem Ruler170.Example.no_phases.{u_1} :
  forall {θ : Real},
  Ruler170.Example.BestAngle θ → (forall {G : Type u_1} [inst._@.Profiles.Phases.1026811755._hygCtx._hyg.8 : MeasurableSpace G]
    (ξ : MeasureTheory.Measure G) [inst._@.Profiles.Phases.1026811755._hygCtx._hyg.13 : MeasureTheory.IsFiniteMeasure ξ] (f : G → Real),
  Eq (MeasureTheory.Measure.real ξ Set.univ) Ruler170.Example.remainderMass → Measurable f → (forall (a : G),
    LE.le (abs (f a)) (OfNat.ofNat 1)) →
  Ruler170.Example.possible θ (MeasureTheory.integral ξ (fun (_a : G) => f _a)) → Ruler170.Example.possible
      (HMul.hMul (OfNat.ofNat 2) θ) (MeasureTheory.integral ξ (fun (a : G) => Ruler170.Example.T₂ (f a))) →
  Ruler170.Example.possible (HMul.hMul (OfNat.ofNat 3) θ) (MeasureTheory.integral ξ (fun (a : G) => Ruler170.Example.T₃ (f a))) →
  False) :=
  _

theorem Ruler170.Example.no_principal :
  forall {θ : Real},
  Ruler170.Example.BestAngle θ → (forall (η : MeasureTheory.Measure Real)
    [inst._@.Profiles.Phases.1521113783._hygCtx._hyg.11 : MeasureTheory.IsProbabilityMeasure η],
  Not
    (forall (k : Nat),
    LE.le (OfNat.ofNat 1) k → LE.le k (OfNat.ofNat 3) → Ruler170.Example.possible (HMul.hMul (Nat.cast k) θ)
      (HMul.hMul Ruler170.Example.remainderMass (MeasureTheory.integral η (fun (x : Real) => Real.cos (HMul.hMul (Nat.cast k) x)))))) :=
  _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

