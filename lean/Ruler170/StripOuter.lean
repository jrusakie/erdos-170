module

public import Ruler170.StripTower

/-! Certificación entera del precio espectral de cada uno de los tres momentos de borde. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

def power : ℕ → Code
  | 0 => C 1
  | n+1 => power n * (C 1-X)

theorem power_rep (t : ℝ) (k : ℕ) : Rep t (power k) ((1-t)^k) := by
  induction k with
  | zero => simpa [power] using rep_C t 1
  | succ k ih =>
    rw [power,pow_succ]
    exact ih.times (by simpa only [Int.cast_one] using (rep_C t 1).minus (rep_X t))

structure Outer where
  turn : List ℤ
  bill : List ℤ

namespace Outer
variable (f : Outer) (p : Panel) (Z k : ℕ) (l : ℤ)

def tab := tower Z (jet f.turn)

def correct := equal (code p.flip * power k) (code f.turn)
def fits := equal (C (10000*l*(p.d*(f.tab Z).d)^2) -
  C (16116*ticks)*(f.tab Z).energy) (code f.bill)
def positive := certify ⟨0,1⟩ ⟨1,1⟩ f.bill

theorem turning (h : f.correct p k = true) (t : ℝ) :
    eval f.turn t = eval p.flip t*(1-t)^k :=
  ((rep t p.flip).times (power_rep t k)).eq (rep t f.turn) h |>.symm

theorem value (s : p.Sound) (b : 0 < (Z:ℝ)) (m : f.correct p k = true)
    (n : f.fits p Z l = true) (e : f.positive = true)
    {x : ℝ} (z : (Z:ℝ) ≤ x) :
    1.6116*‖osc p k x‖^2 ≤ 4*price l := by
  have K := b.trans_le z
  have W : 0 ≤ eval f.bill ((Z/x:ℝ)^2) := by
    apply certify_ok (l:=⟨0,1⟩) (r:=⟨1,1⟩) e
    simpa only [Set.mem_Icc,End.point,Int.cast_zero,Int.cast_one,zero_div,div_one] using
      And.intro (sq_nonneg ((Z:ℝ)/x)) (pow_le_one₀ (div_nonneg b.le K.le) ((div_le_one K).mpr z) : ((Z:ℝ)/x)^2 ≤ 1)
  obtain ⟨D,F⟩ := tower_energy (jet f.turn) b x
  have E := ((rep_C _ (10000*l*(p.d*(f.tab Z).d)^2)).minus
    ((rep_C _ (16116*ticks)).times F)).eq (rep _ f.bill) n
  rw [← E] at W
  unfold tab at W
  push_cast at W
  have A := pow_le_pow_left₀ (mul_nonneg s.dpos.le (norm_nonneg _))
    (poly_bound s (f.turning p k m) K) 2
  have P := s.dpos
  have T : 0 < (ticks:ℝ) := by norm_num [ticks]
  rw [price,← mul_div_assoc,le_div_iff₀ T]
  apply le_of_mul_le_mul_left _
    (show 0 < (p.d:ℝ)^2*((tower Z (jet f.turn)).d:ℝ)^2 by positivity)
  have Y := mul_le_mul_of_nonneg_left A
    (show 0 ≤ (ticks:ℝ)*((tower Z (jet f.turn)).d:ℝ)^2 by positivity)
  linarith only [W,Y]

end Outer

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.Outer.turning
#check @Ruler170.FinitePoly.Strip.Outer.value
#print axioms Ruler170.FinitePoly.Strip.Outer.turning
#print axioms Ruler170.FinitePoly.Strip.Outer.value
