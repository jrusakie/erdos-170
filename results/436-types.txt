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
            (fun (n : Nat) => HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta n)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd n (OfNat.ofNat 1))))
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
                  (fun (n : Nat) =>
                  HDiv.hDiv (Int.cast (Ruler170.Arithmetic.delta n)) (HPow.hPow (OfNat.ofNat 2) (HAdd.hAdd n (OfNat.ofNat 1))))))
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

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

