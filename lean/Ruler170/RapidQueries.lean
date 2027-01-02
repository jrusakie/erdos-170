module

public import Ruler170.RapidGuarded

/-!
# Size of the intermediate curves in the rational procedure

Both probes in every comparison satisfy the bounds, regardless of ties
or the result of earlier comparisons. The stored curves include both
the individual terms and the packed sum. Heights of coefficients and
operation counts are separate questions.
-/

@[expose] public section
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial
namespace Footprint

def Small (D L : ℕ) (g : Curve) : Prop :=
  degreeBound g ≤ L ∧ g.length ≤ capacity L ∧ ∀ c ∈ g, c.cut.x.den ∣ D

theorem Fits.small {s : ℚ} {J L d : ℕ} {g : Curve} (f : Fits s J L g)
    (p : 0 < J) (e : Written d s) (h : 0 < d) (u : Packed g) : Small (J*d) L g := by
  refine ⟨f.degree,f.count p u,fun c hc ↦ ?_⟩
  exact ((f c hc).1.written e).divides (Nat.mul_pos p h)

open Exact.Moving

theorem stored (s : ℚ) (S : Exact.System) (g p : Curve) (n : ℕ) :
    ∀ i ≤ n, Packed (fetch (build s S g p n) i).f := by
  induction n with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact List.nodup_nil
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
    unfold Moving.next solve
    exact packed_pack _

def Probe (D L : ℕ) (s : ℚ) (k : ℕ) : Prop :=
  Small D L (Moving.pair s system Short.seed k).f ∧
  ∀ i ≤ k+8, Small D L (fetch (build s system (Moving.base s Short.seed)
    (Moving.direction s system Short.seed) (k+8)) i).f

theorem Frame.probe {J B : ℕ} (T : Frame Short.seed J B) {s : ℚ} {d : ℕ}
    (e : Written d s) (h : 0 < d) (k : ℕ) : Probe (J*d) (B*(k+8+1)) s k := by
  constructor
  · apply (T.primary s system k).small T.positive e h
    exact pair_packed s system Short.seed k
  intro i hi
  have H := T.lookup s system (k+8) i hi
  have le : B*(i+1) ≤ B*(k+8+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hi 1)
  exact (H.mono le).small T.positive e h (stored _ _ _ _ _ i hi)

end Footprint
open Footprint

theorem search_probes : ∃ J B : ℕ, 0 < J ∧ ∀ j : ℕ,
    let c := Exact.center system Short.seed j
    let d := resolution (j+1)
    let k := 40+2*j
    d ≤ 2^(150+2*(j+1)) ∧ ∀ s : ℚ, s = c - Exact.radius j/3 ∨ s = c + Exact.radius j/3 →
      s.den ∣ d ∧ Probe (J*d) (B*(k+8+1)) s k := by
  obtain ⟨J,B,T⟩ := fixed_frame Short.seed
  refine ⟨J,B,T.positive,fun j ↦ ⟨resolution_bound _,?_⟩⟩
  intro s hs
  have u := both (centers system Short.seed j)
  have e : Written (resolution (j+1)) s := hs.elim (fun a ↦ a.symm ▸ u.1) (fun a ↦ a.symm ▸ u.2)
  exact ⟨e.divides (resolution_pos _),T.probe e (resolution_pos _) _⟩

theorem final_stages : ∃ J B : ℕ, 0 < J ∧ ∀ k : ℕ,
    let d := resolution (2*k)
    let s := right k
    let L := B*(k+8+1)
    Probe (J*d) L s k ∧ ∀ j : ℕ,
      Footprint.Small (J*d) (L*(j+1)) (iterateQ dualSystem s (primal k) j) := by
  obtain ⟨J,B,T⟩ := fixed_frame Short.seed
  refine ⟨J,B,T.positive,fun k ↦ ?_⟩
  have e := right_written k
  refine ⟨T.probe e (resolution_pos _) _,fun j ↦ ?_⟩
  exact (T.two (right k) system k j).2.small T.positive e (resolution_pos _) (iteration_packed _ _ _)

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.search_probes
#check @Ruler170.Rapid.Construct.final_stages
#print axioms Ruler170.Rapid.Construct.search_probes
#print axioms Ruler170.Rapid.Construct.final_stages
