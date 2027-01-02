module

public import Ruler170.RapidConstructed

/-!
# Sharing the fixed inverse

The continuation takes the whole elimination state as an argument before
projecting the matrix. Each use in either direction then has access to
the same tabulated entries. The logical specification is unchanged.
-/

@[expose] public section
open Matrix
open scoped Matrix
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial

@[noinline] def useState {Z : Type} (M : Exact.Mat) (s : Elimination.State 400)
    (f : Exact.System → Z) : Z := f ⟨M,s.X⟩

@[noinline] def preparedWith {Z : Type} (h : Curve) (f : Exact.System → Z) : Z :=
  Elimination.tabMatrix (Exact.System.matrix h) fun M ↦
    useState M (Elimination.run (Exact.System.shift M) (List.finRange 400)) f

theorem preparedWith_eq {Z : Type} (h : Curve) (f : Exact.System → Z) :
    preparedWith h f = f (Exact.System.prepare h) := by
  rw [preparedWith,Elimination.tabMatrix_eq,Exact.System.prepare,Elimination.tabMatrix_eq]
  rfl

def runTrial (S : Exact.System) (n : ℕ) : TrialData :=
  let k := precision n
  let s := Exact.center S Short.seed (2*k) + Exact.radius (2*k)
  let u := Moving.pair s S Short.seed k
  ⟨s,u.x,u.f,iterateQ ⟨S.Mᵀ,S.Nᵀ⟩ s u (rounds k)⟩

@[noinline] def once (n : ℕ) : TrialData :=
  preparedWith Short.seed fun S ↦ runTrial S n

theorem once_eq (n : ℕ) : once n = trials n := by
  rw [once,preparedWith_eq]
  rfl

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.once_eq
#print axioms Ruler170.Rapid.Construct.once
#print axioms Ruler170.Rapid.Construct.once_eq
