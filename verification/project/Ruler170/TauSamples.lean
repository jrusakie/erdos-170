module

public import Ruler170.TauWheel

/-! Muestras de K y B por suma de senos desplazados, incluido el punto central. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

theorem Enc.divide {a : Ball} {x : ℝ} (e : Enc a x) (d : ℤ) (p : 0 < d) :
    Enc (ratio a.mid a.rad d) (x/d) := by
  have P : (0:ℝ) < d := by exact_mod_cast p
  apply ratio_ok P
  rw [mul_left_comm,mul_div_cancel₀ _ P.ne']
  exact e

def recipPi := solve (exactInt 1) circle 1

theorem recipPi_ok : Enc recipPi (1/π) := by
  have e := exact_ok 1
  rw [Int.cast_one] at e
  apply e.quot circle_ok pi_pos
  rw [abs_of_pos (by positivity),Int.cast_one,div_le_iff₀ pi_pos]
  linarith only [pi_gt_three]

def node (i : ℤ) := (i:ℝ)*dx

def sample (i : ℤ) :=
  if i = 0 then omegaB else solve (cycleZ i).im (times i mesh) 242

theorem sample_ok (i : ℤ) : Enc (sample i) (Band.S (node i)) := by
  rw [sample]
  split
  · rename_i h
    rw [node,h,Int.cast_zero,zero_mul,Band.center]
    exact omega_ok
  exact sine_sample (cycleZ_ok i).2 (mesh_ok.times i)

def shiftSum (i : ℤ) (p : Spin) (s : Ball) :=
  solve ((cycleZ i).compose p.reverse).im (times i mesh-s) 242 +
  solve ((cycleZ i).compose p).im (times i mesh+s) 242

theorem shiftSum_ok (i : ℤ) {p : Spin} {s : Ball} {y : ℝ}
    (h : Rot p (Band.Ω*y)) (e : Enc s y) :
    Enc (shiftSum i p s) (Band.S (node i-y) + Band.S (node i+y)) := by
  have r := (cycleZ_ok i).compose h.reverse
  have t := (cycleZ_ok i).compose h
  rw [← sub_eq_add_neg,← mul_sub] at r
  rw [← mul_add] at t
  exact (sine_sample r.2 ((mesh_ok.times i).sub e)).add
    (sine_sample t.2 ((mesh_ok.times i).add e))

def pair2 (i : ℤ) := shiftSum i twice (times 2 small)
def pair4 (i : ℤ) := shiftSum i four (times 4 small)

theorem pair2_ok (i : ℤ) :
    Enc (pair2 i) (Band.S (node i-2*Band.s₀)+Band.S (node i+2*Band.s₀)) := by
  have e := small_ok.times 2
  rw [Int.cast_ofNat] at e
  exact shiftSum_ok i twice_ok e

theorem pair4_ok (i : ℤ) :
    Enc (pair4 i) (Band.S (node i-4*Band.s₀)+Band.S (node i+4*Band.s₀)) := by
  have e := small_ok.times 4
  rw [Int.cast_ofNat] at e
  exact shiftSum_ok i four_ok e

def share (a : Ball) (d : ℤ) := ratio a.mid a.rad d

def smallK (i : ℤ) := (centerB*sample i + share (pair2 i) 4) * recipPi
def smallB (i : ℤ) :=
  ((centerB*centerB + frac 1 8)*sample i +
    share centerB 2 * pair2 i + share (pair4 i) 16) * recipPi

theorem smallK_ok (i : ℤ) : Enc (smallK i) (Band.K (node i)) := by
  have e := (pair2_ok i).divide 4 (by decide)
  rw [Int.cast_ofNat] at e
  rw [Band.K,← mul_one_div]
  exact ((center_ok.mul (sample_ok i)).add e).mul recipPi_ok

theorem smallB_ok (i : ℤ) : Enc (smallB i) (Band.B (node i)) := by
  have a := frac_ok 1 8 (by decide)
  have b := center_ok.divide 2 (by decide)
  have d := (pair4_ok i).divide 16 (by decide)
  rw [Int.cast_one,Int.cast_ofNat] at a
  rw [Int.cast_ofNat] at b d
  rw [Band.B,sq,← mul_one_div]
  exact ((((center_ok.mul center_ok).add a).mul (sample_ok i)).add
    (b.mul (pair2_ok i)) |>.add d).mul recipPi_ok

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @smallK_ok
#check @smallB_ok
#print axioms sample_ok
#print axioms shiftSum_ok
#print axioms smallK_ok
#print axioms smallB_ok
