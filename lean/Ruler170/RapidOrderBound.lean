module

public import Ruler170.RapidSites

/-! The two indices of a quadratic term sum to the preceding order. -/

@[expose] public section
namespace Ruler170.Rapid.Construct.Footprint.Frame
open Exact PolynomialTrial Exact.Moving

variable {h : Curve} {J B : ℕ} (T : Frame h J B)
include T

theorem single (s a : ℚ) : Fits s J B [⟨⟨s,true⟩,.scalar a⟩] :=
  Fits.cons.mpr ⟨⟨T.first s,show 3 ≤ B from (by omega : 3 ≤ 5).trans T.large⟩,Fits.nil⟩

theorem residual_bound (s : ℚ) :
    Fits s J (B+B) (residual s (Moving.base s h)) := by
  have g := T.base s
  have b : B ≤ B+B := Nat.le_add_right _ _
  exact ((((g.mono b).scale _).append (g.cross g)).append ((T.single s _).mono b)).pack

theorem solved {s : ℚ} (S : Exact.System) (z : ℚ) {k : ℕ} {f : Curve}
    (b : B ≤ k) (p : Fits s J k f) :
    Fits s J k (solve s S (Moving.direction s S h) z f).f := by
  unfold solve
  dsimp only
  apply Fits.pack
  apply Fits.append (T.invert S p b)
  exact ((T.direction s S).mono b).scale _

theorem advance (s : ℚ) (S : Exact.System) {n : ℕ} {X : ℕ → Item}
    (ok : ∀ i ≤ n, Fits s J (B*(i+1)) (X i).f) :
    Fits s J (B*(n+1+1)) (Moving.next s S (Moving.base s h)
      (Moving.direction s S h) n X).f := by
  have double : B+B ≤ B*(n+1+1) := by
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have b := (Nat.le_add_right B B).trans double
  have e : Fits s J (B*(n+1+1)) (discrepancy s S (Moving.base s h) (X n)) := by
    have l := (T.base s).cross (ok n le_rfl)
    have r := (ok n le_rfl).cross (T.base s)
    rw [Nat.add_comm B,← Nat.mul_succ] at l
    rw [← Nat.mul_succ] at r
    exact (l.append r).append (((T.action s _ _).mono b).scale _)
  have d : Fits s J (B*(n+1+1))
      (Curve.many (n+1) fun i ↦ quadratic (X i) (X (n-i))) := by
    apply Fits.collect
    intro i
    have u : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have l := ok i u
    have r := ok (n-i) (Nat.sub_le _ _)
    have v := l.cross r
    rw [← Nat.mul_add,show i.val+1+(n-i.val+1) = n+1+1 by omega] at v
    exact ((r.mono (Nat.mul_le_mul_left B (by omega))).scale _).append v
  have r : Fits s J (B*(n+1+1))
      (if n = 0 then residual s (Moving.base s h) else []) := by
    split
    · exact (T.residual_bound s).mono double
    exact Fits.nil
  exact T.solved S _ b (((r.append e).append d).pack.scale _)

theorem lookup (s : ℚ) (S : Exact.System) (n : ℕ) :
    ∀ i ≤ n, Fits s J (B*(i+1))
      (fetch (build s S (Moving.base s h) (Moving.direction s S h) n) i).f := by
  induction n with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact Fits.nil
  | succ n ih =>
    intro i hi
    rw [build]
    rcases lt_or_eq_of_le hi with l|l
    · unfold fetch
      rw [Array.getElem?_push,Moving.size,ite_eq_right l.ne]
      exact ih i (by omega)
    subst i
    unfold fetch
    rw [Array.getElem?_push,Moving.size,ite_eq_left rfl,Option.getD_some]
    exact T.advance s S ih

theorem primary (s : ℚ) (S : Exact.System) (k : ℕ) :
    Fits s J (B*(k+8+1)) (Moving.pair s S h k).f := by
  have b : B ≤ B*(k+8+1) := by rw [Nat.mul_succ]; omega
  unfold Moving.pair combine
  dsimp only
  apply Fits.pack
  apply Fits.append ((T.base s).mono b)
  apply Fits.pack
  apply Fits.collect
  intro i
  have u : i.val ≤ k+8 := Nat.le_of_lt_succ i.isLt
  exact (T.lookup s S _ i u).mono (Nat.mul_le_mul_left B (by omega))

end Ruler170.Rapid.Construct.Footprint.Frame
#print axioms Ruler170.Rapid.Construct.Footprint.Frame.primary
