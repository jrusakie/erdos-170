module

public import Ruler170.TapMirror

/-! Error cúbico en las unidades enteras de los dos signos de Gram. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open IntegerAxes

def Vertex (r : ℤ) := r = 71 ∨ r = -48

structure Safe (T : Table) (c : ℝ) : Prop where
  ok : chain knot T.rows = true
  good : Borel.Good T.val
  bound : ∀ t, |c + T.val t| ≤ 16

theorem safe {T : Table} {c j k u : ℝ} {o : ℕ} (a : T.Checked c j k o u)
    (b : j ≤ 1024) (q : |c| ≤ 16) : Safe T c := by
  refine ⟨a.ok,a.good.1,fun t ↦ ?_⟩
  by_cases m : t ∈ Icc b₀ 1
  · have H := (a.energy t m).1
    rw [abs_le]
    constructor <;> nlinarith only [H,b,sq_nonneg (T.der t)]
  rw [(Table.off a.ok m).1,add_zero]
  exact q

variable {r : ℤ}

theorem Vertex.lag (v : Vertex r) : Safe (phi r) base := by
  have C : |base| ≤ 16 := by norm_num [base,centre]
  rcases v with rfl|rfl
  · exact safe top_phi (by norm_num) C
  exact safe bottom_phi (by norm_num) C

theorem Vertex.line (v : Vertex r) : Safe (eta r) 0 := by
  rcases v with rfl|rfl
  · exact safe top_eta (by norm_num) (by norm_num)
  exact safe bottom_eta (by norm_num) (by norm_num)

theorem Safe.transfer {T : Table} {c v : ℝ} (p : Safe T c) (z : ℝ) (h : |v| ≤ 2^40) :
    |v * tap hyper (fun x ↦ c + T.val x) z - v * sample T c z| ≤ 0.005 := by
  rw [← tap_sample p.ok p.good]
  exact scaled_error ((Borel.Good.const c).add p.good) p.bound z h

def lagScale (d : ℕ) := 2^34 * exp (-2*delay d)
def minusScale (m : ℕ) := 2^33 * exp (2*(m:ℝ)*dx)
def plusScale (m : ℕ) := 2^35 * exp (-2*(m:ℝ)*dx)

theorem lagScale_le (d : ℕ) : |lagScale d| ≤ 2^40 := by
  have C : -2*delay d ≤ 1 := by
    unfold delay
    linarith only [Band.mesh_upper,mul_nonneg (Nat.cast_nonneg d (α := ℝ)) dx_pos.le]
  unfold lagScale
  rw [abs_of_pos (by positivity)]
  linarith only [(exp_le_exp.mpr C).trans exp_one_lt_three.le]

theorem minusScale_le {m : ℕ} (h : m < 2831) : |minusScale m| ≤ 2^40 := by
  have C : 2*(m:ℝ)*dx ≤ 4 := by
    have D : (m:ℝ) ≤ 2830 := by exact_mod_cast (show m ≤ 2830 by omega)
    linarith only [Band.mesh_upper,mul_le_mul_of_nonneg_right D dx_pos.le]
  have E : exp 4 ≤ 81 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4).trans (by norm_num)
  unfold minusScale
  rw [abs_of_pos (by positivity)]
  linarith only [(exp_le_exp.mpr C).trans E]

theorem plusScale_le (m : ℕ) : |plusScale m| ≤ 2^40 := by
  have C : -2*(m:ℝ)*dx ≤ 0 := by
    linarith only [mul_nonneg (Nat.cast_nonneg m (α := ℝ)) dx_pos.le]
  unfold plusScale
  rw [abs_of_pos (by positivity)]
  linarith only [exp_le_exp.mpr C,exp_zero]

theorem xi_error (v : Vertex r) (d : Cell) :
    |2^34*(plan chosenTable).xi (r/10000) d -
      lagScale d.val * sample (phi r) base (d.val*dx)| ≤ 0.005 := by
  rw [xi_eq r v.lag.ok,← mul_assoc]
  exact v.lag.transfer _ (lagScale_le _)

theorem minus_error (v : Vertex r) {m : ℕ} (h : m < 2831) :
    |2^34*(plan chosenTable).zMinus (r/10000) m -
      minusScale m * sample (eta r) 0 (2*b₀ + delay m)| ≤ 0.005 := by
  rw [Plan.zMinus,antiTap_eq,← mul_assoc,
    show 2^34*(exp (2*(m:ℝ)*dx)/2) = minusScale m by unfold minusScale; ring]
  exact v.line.transfer _ (minusScale_le h)

theorem plus_error (v : Vertex r) (m : ℕ) :
    |2^36*(plan chosenTable).zPlus (r/10000) m -
      plusScale m * sample (eta r) 0 (2*b₀ + delay m)| ≤ 0.005 := by
  rw [Plan.zPlus,antiTap_eq,← mul_assoc,
    show 2^36*(exp (-2*(m:ℝ)*dx)/2) = plusScale m by unfold plusScale; ring]
  exact v.line.transfer _ (plusScale_le m)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.xi_error
#check @Cubic.minus_error
#check @Cubic.plus_error
#print axioms Cubic.xi_error
#print axioms Cubic.minus_error
#print axioms Cubic.plus_error
