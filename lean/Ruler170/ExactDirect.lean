module

public import Ruler170.ExactWindow
public import Ruler170.Density

/-!
# A closed partial reader for the original numerators

The initial decisions use integer margins. A failed decision later on
gives a near half integer and hence an explicit separation estimate.
-/

@[expose] public section
open SparseRulers.Reference Finset Filter
open scoped Topology
namespace Ruler170.Exact.Window
open Short Bands Stationary

def direct (n : ℕ) : Option ℤ :=
  if n ≤ 135 then some (early n:ℤ)
  else Bands.test n (2^n*Short.value (n+n))

def digit (n : ℕ) : Option ℤ := Balanced.signed direct n

structure Report : Prop where
  entry : ∀ n k, direct n = some k → k = (Arithmetic.u n:ℤ)
  sign : ∀ n k, digit n = some k → k = Arithmetic.delta n
  first : ∀ n < 135, digit n = some (Arithmetic.delta n)
  sparse : Rare direct 108
  intervals : ∀ k N, N < stop k 108 → (misses digit N).card ≤ 2*k
  exceptions : ∀ N, (misses digit N).card ≤ 2*Nat.log 2 N
  negligible : Tendsto (fun N : ℕ => ((misses digit N).card:ℝ)/N) atTop (𝓝 0)

variable (H : |(start:ℝ)-rulerConstant| < (shortError:ℝ))
  (A : ∀ n, |(Short.value n:ℝ)-rulerConstant| < (1/2:ℝ)^n)
  (E : Envelope)

include H E in
theorem initial_ok (n : ℕ) (hn : n ≤ 135) : Arithmetic.u n = early n := by
  obtain ⟨hl,hu⟩ := abs_lt.mp H
  have l := (Rat.cast_lt (K := ℝ)).mpr around.1
  have u := (Rat.cast_lt (K := ℝ)).mpr around.2
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_add,Rat.cast_one] at l u
  have G := E n
  rw [← show ((2^n:ℕ):ℝ) = 2^n by simp] at G
  exact correct (certified n hn) (by positivity) (by norm_num [size])
    (by linarith only [l,hu]) (by linarith only [u,hl]) G.1 G.2

private theorem cast (n : ℕ) : Bands.test n ((2:ℝ)^n*(Short.value (n+n):ℝ)) =
    Bands.test n (2^n*Short.value (n+n)) := by
  simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using
    test_cast n ((2:ℚ)^n*Short.value (n+n))

include H A E in
theorem knows (n : ℕ) (k : ℤ) (e : direct n = some k) : k = (Arithmetic.u n:ℤ) := by
  unfold direct at e
  split at e
  · next h => rw [← Option.some.inj e,initial_ok H E n h]
  rw [← cast] at e
  exact tested E (scaled (A _)) e

include A in
theorem absent {n : ℕ} (e : direct n = none) :
    136 ≤ n ∧ ∃ k : ℤ, |(2:ℝ)^n*rulerConstant - (k + 1/2:ℝ)| < 2^25/2^n := by
  unfold direct at e
  split at e
  · contradiction
  rw [← cast] at e
  exact ⟨by omega,_,near (scaled (A _)) e⟩

include A in
theorem gaps : Rare direct 108 := by
  refine ⟨fun _ e => (absent A e).1,?_⟩
  intro n m lt f g
  obtain ⟨lo,a,p⟩ := absent A f
  obtain ⟨_,b,q⟩ := absent A g
  exact lt_of_not_ge (fun e => separated_half lt (by omega) e p q)

include H A E in
theorem proof : Report := by
  have r := gaps A
  refine ⟨knows H A E,?_,?_,r,fun _ _ => count_signs r,log_count (by decide) r,
    density (by decide) r⟩
  · intro n k u
    unfold digit Balanced.signed at u
    split at u
    · rename_i i j f g
      rw [← Option.some.inj u,knows H A E n i f,knows H A E (n+1) j g]
      rfl
    contradiction
  intro n hn
  simp only [digit,Balanced.signed,direct,ite_eq_left hn.le,
    ite_eq_left (show n+1 ≤ 135 from hn),Arithmetic.delta,
    initial_ok H E n hn.le,initial_ok H E (n+1) hn]

end Ruler170.Exact.Window
#print axioms Ruler170.Exact.Window.proof
