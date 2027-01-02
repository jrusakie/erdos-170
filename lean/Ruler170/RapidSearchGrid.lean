module

public import Ruler170.RapidTrialBound
public import Mathlib.Data.Rat.Lemmas

/-!
# A denominator for every point queried in the trisection

The rational comparisons can be expensive. Their answers only choose one of
two points on a predetermined grid. The same estimate propagates to all knots
of the final curves, irrespective of how many correlations were taken.
-/

@[expose] public section
namespace Ruler170.Rapid.Construct
namespace Footprint
open Exact PolynomialTrial

def resolution (j : ℕ) := 10^45 * 3^j

theorem resolution_pos (j : ℕ) : 0 < resolution j := by unfold resolution; positivity

theorem resolution_bound (j : ℕ) : resolution j ≤ 2^(150+2*j) := by
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul (by decide : 10^45 ≤ 2^150) (Nat.pow_le_pow_left (by decide) j)

def Written (d : ℕ) (x : ℚ) : Prop := ∃ a : ℤ, (d:ℚ)*x = a

theorem Written.divides {d : ℕ} {x : ℚ} (w : Written d x) (h : 0 < d) :
    x.den ∣ d := by
  obtain ⟨a,ha⟩ := w
  have E : x = (a:ℚ) / (d:ℤ) := by
    rw [Int.cast_natCast,eq_div_iff (by positivity : (d:ℚ) ≠ 0),mul_comm]
    exact ha
  have H := Rat.den_dvd a d
  rw [Rat.divInt_eq_div,← E] at H
  exact Int.natCast_dvd_natCast.mp H

theorem at_radius (j : ℕ) :
    (resolution j:ℚ)*Exact.radius j = 10^39 * 2^j := by
  rw [resolution,Exact.radius,div_pow]
  push_cast
  norm_num
  field_simp
  ring

theorem both {c : ℚ} {j : ℕ} (p : Written (resolution j) c) :
    Written (resolution (j+1)) (c - Exact.radius j/3) ∧
    Written (resolution (j+1)) (c + Exact.radius j/3) := by
  obtain ⟨a,h⟩ := p
  have r : resolution (j+1) = resolution j * 3 := by
    unfold resolution
    rw [pow_succ 3 j,mul_assoc]
  rw [r]
  refine ⟨⟨3*a-10^39*2^j,?_⟩,⟨3*a+10^39*2^j,?_⟩⟩
  · push_cast
    linear_combination 3*h - at_radius j
  push_cast
  linear_combination 3*h + at_radius j

theorem centers (S : Exact.System) (h : Curve) (j : ℕ) :
    Written (resolution j) (Exact.center S h j) := by
  induction j with
  | zero =>
    exact ⟨160197160517235491630022977709940886996095991,by
      norm_num [resolution,Exact.center,bRef]⟩
  | succ j ih =>
    rw [Exact.center,Exact.choose]
    split
    · exact (both ih).1
    exact (both ih).2

theorem right_written (k : ℕ) : Written (resolution (2*k)) (right k) := by
  obtain ⟨a,ha⟩ := centers system Short.seed (2*k)
  refine ⟨a+10^39*2^(2*k),?_⟩
  rw [right,mul_add,ha,at_radius]
  push_cast
  rfl

theorem Site.written {s x : ℚ} {J L d : ℕ} (u : Site s J L x) (v : Written d s) :
    Written (J*d) x := by
  obtain ⟨a,b,_,_,e⟩ := u
  obtain ⟨r,z⟩ := v
  refine ⟨a*d+b*r,?_⟩
  push_cast
  linear_combination (d:ℚ)*e + (b:ℚ)*z

theorem Frame.grid {h : Curve} {J B : ℕ} (H : Frame h J B)
    {s : ℚ} (S : Exact.System) (k j : ℕ) (p : Written (resolution (2*k)) s) :
    let u := Moving.pair s S h k
    let d := resolution (2*k)
    let T : TrialData := ⟨s,u.x,u.f,iterateQ dualSystem s u j⟩
    d ≤ 2^(150+2*(2*k)) ∧ T.s.den ∣ d ∧
    ∀ c ∈ T.g ++ T.q, c.cut.x.den ∣ J*d := by
  obtain ⟨g,q⟩ := H.two s S k j
  intro u d T
  have hd := resolution_pos (2*k)
  refine ⟨resolution_bound _,p.divides hd,?_⟩
  intro c hc
  exact (((g.append q) c hc).1.written p).divides (Nat.mul_pos H.positive hd)

end Footprint
open Footprint Exact

theorem search_grid : ∃ J : ℕ, 0 < J ∧ ∀ n : ℕ,
    let k := precision n
    let D := resolution (2*k)
    let T := trials n
    D ≤ 2^(150+2*(2*k)) ∧ T.s.den ∣ D ∧
    ∀ c ∈ T.g ++ T.q, c.cut.x.den ∣ J*D := by
  obtain ⟨J,B,H⟩ := fixed_frame Short.seed
  refine ⟨J,H.positive,fun n ↦ ?_⟩
  intro k D T
  exact H.grid system k (rounds k) (right_written k)

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.search_grid
#print axioms Ruler170.Rapid.Construct.Footprint.centers
#print axioms Ruler170.Rapid.Construct.search_grid
