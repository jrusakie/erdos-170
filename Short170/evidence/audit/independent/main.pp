theorem Erdos170.erdos170 :
  Filter.Tendsto (fun (n : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F n)) (Real.sqrt (Nat.cast n))) Filter.atTop
    (nhds Erdos170.erdos170.answer) :=
  _

def Erdos170.erdos170.answer : Real := Ruler170.value

theorem Erdos170.erdos170.effective (n : Nat) :
  LT.lt (abs (HSub.hSub (HDiv.hDiv (Nat.cast (Ruler170.numerator n)) (HPow.hPow (OfNat.ofNat 2) n)) Erdos170.erdos170.answer))
    (HDiv.hDiv (OfNat.ofNat 1) (HPow.hPow (OfNat.ofNat 2) n)) :=
  _

theorem Erdos170.erdos170.explicit :
  And
    (Filter.Tendsto (fun (n : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F n)) (Real.sqrt (Nat.cast n))) Filter.atTop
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
      (Filter.Tendsto (fun (n : Nat) => HDiv.hDiv (Nat.cast (Erdos170.F n)) (Real.sqrt (Nat.cast n))) Filter.atTop (nhds x))) :=
  _

theorem Erdos170.erdos170.rationals : IsGLB Short170.offers Erdos170.erdos170.answer := _

theorem Erdos170.mem_exact (N : Nat) (A : Finset Nat) :
  Iff (Membership.mem (Erdos170.PerfectRulersLengthN N) A)
    (And (AutocorrRulers.CarryFolding.IsCompleteRestrictedRuler N A) (Finset.Nonempty A)) :=
  _

theorem Erdos170.at_zero : Eq (Erdos170.F (OfNat.ofNat 0)) (OfNat.ofNat 1) := _

theorem Short170.all_spans :
  forall {s : Nat},
  LT.lt (OfNat.ofNat 0) s → (forall {A : Finset Nat},
  AutocorrRulers.CarryFolding.IsCompleteRestrictedRuler s A → Filter.Eventually
    (fun (N : Nat) =>
    Exists
      (fun (B : Finset Nat) =>
      And (AutocorrRulers.CarryFolding.IsCompleteRestrictedRuler N B)
        (LE.le (HDiv.hDiv (Nat.cast (Finset.card B)) (Real.sqrt (Nat.cast N)))
          (HDiv.hDiv (HAdd.hAdd (Nat.cast (Finset.card A)) (OfNat.ofNat 5)) (Real.sqrt (Nat.cast s)))))) Filter.atTop) :=
  _

theorem Short170.convergence : Filter.Tendsto Short170.cost Filter.atTop (nhds Short170.C) := _

theorem Erdos170.finite_floor (N : Nat) :
  forall {t : Nat},
  LE.le (OfNat.ofNat 2) t → LE.le
    (HMul.hMul (HMul.hMul (HPow.hPow t (OfNat.ofNat 5)) (HPow.hPow (HSub.hSub t (OfNat.ofNat 1)) (OfNat.ofNat 3)))
      (HDiv.hDiv N (HSub.hSub (HPow.hPow t (OfNat.ofNat 3)) t)))
    (HMul.hMul (HPow.hPow (Erdos170.F N) (OfNat.ofNat 2)) (Ruler170.count t)) :=
  _

theorem Short170.above :
  forall {t : Nat},
  LE.le (OfNat.ofNat 2) t → LT.lt (HMul.hMul (Nat.cast t) Short170.C)
    (HAdd.hAdd (Nat.cast (Ruler170.cut t)) (HDiv.hDiv (OfNat.ofNat 23) (OfNat.ofNat 6))) :=
  _

theorem Short170.below :
  forall {t : Nat},
  LE.le (OfNat.ofNat 2) t → LE.le (HSub.hSub (Nat.cast (Ruler170.cut t)) (OfNat.ofNat 6)) (HMul.hMul (Nat.cast t) Short170.C) :=
  _

def Short170.offers :
  Set Real :=
  Set.ofPred
    (fun (x : Real) =>
    Exists
      (fun (m : Nat) =>
      And (LE.le (OfNat.ofNat 2) m)
        (Exists
          (fun (b : AutocorrRulers.Profile.HeightProfile m) =>
          And (Short170.RationalLeft b)
            (And (forall (i : Fin m) (e : Fin (OfNat.ofNat 2)), LT.lt (OfNat.ofNat 1) (AutocorrRulers.Profile.HeightProfile.CPlus b b i e))
              (Eq x (AutocorrRulers.Profile.HeightProfile.mass b)))))))

theorem Short170.effective_offer :
  forall {t : Nat},
  LE.le (OfNat.ofNat 7) t → Exists
    (fun (x : Real) =>
    And (Membership.mem Short170.offers x)
      (And (LE.le Short170.C x) (LT.lt x (HAdd.hAdd Short170.C (HDiv.hDiv (OfNat.ofNat 10) (Nat.cast t)))))) :=
  _

theorem AutocorrRulers.Tower.erdos_170_autocorrelation_bound :
  forall {ν : Nat},
  LE.le (OfNat.ofNat 2) ν → (forall (b : AutocorrRulers.Profile.HeightProfile ν),
  (forall (i : Fin ν) (e : Fin (OfNat.ofNat 2)), LE.le (OfNat.ofNat 1) (AutocorrRulers.Profile.HeightProfile.CPlus b b i e)) →
  (forall (ε : Real),
  LT.lt (OfNat.ofNat 0) ε → (forall (L : Nat),
  Exists
    (fun (N : Nat) =>
    And (GT.gt N L)
      (Exists
        (fun (A : Finset Nat) =>
        And (AutocorrRulers.CarryFolding.IsCompleteRestrictedRuler N A)
          (LE.le (HDiv.hDiv (HPow.hPow (Nat.cast (Finset.card A)) (OfNat.ofNat 2)) (Nat.cast N))
            (HAdd.hAdd (HPow.hPow (AutocorrRulers.Profile.HeightProfile.mass b) (OfNat.ofNat 2)) ε)))))))) :=
  _

theorem Short170.price :
  forall {t : Nat},
  LE.le (OfNat.ofNat 2) t → (forall {a : Fin (HPow.hPow t (OfNat.ofNat 3)) → Nat},
  Eq (Finset.sum Finset.univ (fun (i : Fin (HPow.hPow t (OfNat.ofNat 3))) => a i)) (HPow.hPow t (OfNat.ofNat 4)) → Eq
    (HMul.hMul (Nat.cast t) (AutocorrRulers.Profile.HeightProfile.mass (Short170.profile a)))
    (HSub.hSub (HAdd.hAdd (Nat.cast (Short170.root t)) (HDiv.hDiv (OfNat.ofNat 23) (OfNat.ofNat 6)))
      (HDiv.hDiv (OfNat.ofNat 1) (HMul.hMul (OfNat.ofNat 6) (Nat.cast t))))) :=
  _

theorem Ruler170.start : Eq (Ruler170.numerator (OfNat.ofNat 0)) (OfNat.ofNat 2) := _

def Ruler170.Arithmetic.delta (a._@._internal._hyg.0 : Nat) : Int :=
  HSub.hSub (Nat.cast (Ruler170.Arithmetic.u (HAdd.hAdd a._@._internal._hyg.0 (OfNat.ofNat 1))))
    (HMul.hMul (OfNat.ofNat 2) (Nat.cast (Ruler170.Arithmetic.u a._@._internal._hyg.0)))

def Ruler170.Arithmetic.tally (n : Nat) : Nat :=
  Finset.sum (Finset.range (HMul.hMul (OfNat.ofNat 3) n)) (fun (i : Nat) => Ruler170.Arithmetic.gate n (HAdd.hAdd i (OfNat.ofNat 1)))

def Ruler170.digit (a._@._internal._hyg.0 : Nat) : Int :=
  HSub.hSub (Nat.cast (Ruler170.numerator (HAdd.hAdd a._@._internal._hyg.0 (OfNat.ofNat 1))))
    (HMul.hMul (OfNat.ofNat 2) (Nat.cast (Ruler170.numerator a._@._internal._hyg.0)))

def Ruler170.numerator (n : Nat) : Nat := HDiv.hDiv (HAdd.hAdd (Ruler170.cut (Ruler170.scale n)) (OfNat.ofNat 24)) (OfNat.ofNat 48)

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

