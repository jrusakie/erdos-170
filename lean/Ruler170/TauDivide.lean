module

public import Ruler170.TauBall

/-! Cociente con cota previa del resultado, también en el origen removible. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

/-- La información es una ecuación lineal, no una premisa de que
la cifra usada en el denominador sea distinta de cero. -/
def solve (a b : Ball) (M : ℤ) : Ball :=
  if b.mid = 0 then ⟨0,base*M⟩ else
  let e := base*(a.rad+b.rad*M)
  if 0 < b.mid then ratio (base*a.mid) e b.mid
  else ratio (-(base*a.mid)) e (-b.mid)

variable {a b : Ball} {x y z : ℝ} {M : ℤ}

theorem Enc.solve (h : Enc a x) (g : Enc b y) (e : y*z = x) (u : |z| ≤ M) :
    Enc (Tau.solve a b M) z := by
  unfold Tau.solve
  have P := base_pos
  split
  · simp only [Enc,Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos P,Int.cast_mul]
    exact mul_le_mul_of_nonneg_left u P.le
  rename_i n
  have w : |((base*a.mid:ℤ):ℝ) - b.mid*((base:ℝ)*z)| ≤
      ((base*(a.rad+b.rad*M):ℤ):ℝ) := by
    push_cast
    rw [show (base:ℝ)*a.mid-b.mid*((base:ℝ)*z) =
        base * ((a.mid-base*x)-(b.mid-base*y)*z) by rw [← e]; ring,
        abs_mul,abs_of_pos P]
    refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add h ?_)) P.le
    rw [abs_mul]
    exact mul_le_mul g u (abs_nonneg _) g.nonneg
  dsimp only
  split
  · rename_i p
    exact ratio_ok (by exact_mod_cast p) w
  rename_i k
  have q : 0 < -b.mid := by omega
  apply ratio_ok (by exact_mod_cast q : (0:ℝ) < (-b.mid:ℤ))
  rwa [Int.cast_neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]

theorem Enc.quot (h : Enc a x) (g : Enc b y) (p : 0 < y) (u : |x/y| ≤ M) :
    Enc (Tau.solve a b M) (x/y) :=
  h.solve g (mul_div_cancel₀ _ p.ne') u

theorem sine_sample {z : ℝ} (s : Enc a (sin (Band.Ω*z))) (t : Enc b z) :
    Enc (solve a b 242) (Band.S z) := by
  apply s.solve t
  · by_cases e : z = 0
    · simp [e]
    rw [Band.off e,mul_div_cancel₀ _ e]
  rw [Band.S,abs_mul,abs_of_pos Band.omega_pos,Int.cast_ofNat]
  exact (mul_le_of_le_one_right Band.omega_pos.le (abs_sinc_le_one _)).trans Band.freq_upper

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @Enc.solve
#check @Enc.quot
#check @sine_sample
#print axioms Enc.solve
#print axioms Enc.quot
#print axioms sine_sample
