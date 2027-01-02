module

public import Ruler170.TapRound

/-! Dos mallas enteras para los retardos y las antidiagonales. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def offset : ℤ := scale*offsetNum / offsetDen

def lagSite (d : ℕ) := (d:ℤ)*pitch
def lineSite (m : ℕ) := 2*place knot + ((m:ℤ)-163)*pitch

def readNodes (T : Table) (C j : ℤ) :=
  triple C (node T (j-pitch)) (node T j) (node T (j+pitch))

def lagNodes (r : ℤ) (d : ℕ) := readNodes (phi r) offset (lagSite d)
def lineNodes (r : ℤ) (m : ℕ) := readNodes (eta r) 0 (lineSite m)

theorem lagSite_eq (d : ℕ) : site (lagSite d) = d*dx := by
  rw [lagSite,site,Int.cast_mul,Int.cast_natCast,mul_div_assoc,pitch_eq]

theorem lineSite_eq (m : ℕ) : site (lineSite m) = 2*b₀ + delay m := by
  have E := place_eq knot
  rw [site,knot_eq] at E
  rw [lineSite,site,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_ofNat,add_div,mul_div_assoc,mul_div_assoc,E,pitch_eq,delay]

theorem offset_close : |(offset:ℝ) - scale*base| ≤ 1 := by
  rw [base,← offset_eq]
  exact lower_cost (by norm_num [offsetDen]) _

variable {T : Table} {c : ℝ} {C j r : ℤ}

theorem read_cost (h : chain knot T.rows = true) (D : (0:ℝ) < T.den)
    (a : |(C:ℝ) - scale*c| ≤ 1) (u : site j + dx ≤ 3) :
    |(readNodes T C j:ℝ) - scale*sample T c (site j)| ≤ 2000000 := by
  have L := node_near h D (j := j-pitch) (by rw [prev_site]; linarith only [u,dx_pos])
  have M := node_near h D (j := j) (by linarith only [u,dx_pos])
  have R := node_near h D (j := j+pitch) (by rw [next_site]; exact u)
  rw [prev_site] at L
  rw [next_site] at R
  exact triple_cost a L M R

theorem lag_cost (v : Vertex r) (d : Cell) :
    |(lagNodes r d.val:ℝ) - scale * sample (phi r) base (d.val*dx)| ≤ 2000000 := by
  have P : (0:ℝ) < (phi r).den := by
    rcases v with rfl|rfl
    · exact top_phi.pos
    exact bottom_phi.pos
  rw [← lagSite_eq]
  apply read_cost v.lag.ok P offset_close
  have D : (d.val:ℝ) ≤ 1415 := by exact_mod_cast (show d.val ≤ 1415 by omega)
  rw [lagSite_eq]
  linarith only [Band.mesh_upper,mul_le_mul_of_nonneg_right D dx_pos.le]

theorem line_cost (v : Vertex r) {m : ℕ} (h : m < 2831) :
    |(lineNodes r m:ℝ) - scale * sample (eta r) 0 (2*b₀ + delay m)| ≤ 2000000 := by
  have P : (0:ℝ) < (eta r).den := by
    rcases v with rfl|rfl
    · exact top_eta.pos
    exact bottom_eta.pos
  rw [← lineSite_eq]
  apply read_cost v.line.ok P (by norm_num)
  have D : (m:ℝ) ≤ 2830 := by exact_mod_cast (show m ≤ 2830 by omega)
  rw [lineSite_eq,delay]
  linarith only [Band.mesh_upper,mul_le_mul_of_nonneg_right D dx_pos.le,
    show b₀ < 0.161 by norm_num [b₀] ]

theorem Safe.sample_bound (v : Safe T c) (z : ℝ) : |sample T c z| ≤ 32 := by
  have H (s : ℝ) (u : s ∈ zone z) : ‖(c+T.val s) * weight (portion z s)‖ ≤ 16 := by
    have L := Trace.width u
    have U : portion z s ≤ dx := sub_le_self _ (abs_nonneg _)
    have W : |weight (portion z s)| ≤ 1 := by
      rw [weight,abs_of_pos (by positivity)]
      linarith only [U,Band.mesh_upper,pow_le_pow_left₀ L.le (U.trans Band.mesh_upper) 3]
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (v.bound s) W (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have R := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := zone z) measure_Ioo_lt_top H
  rw [← tap_sample v.ok v.good,tap,abs_div,abs_of_pos dx_pos,div_le_iff₀ dx_pos,← Real.norm_eq_abs]
  apply R.trans
  rw [zone,Real.volume_real_Ioo_of_le (by linarith only [dx_pos])]
  exact le_of_eq (by ring)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.lag_cost
#check @Cubic.line_cost
#check @Cubic.Safe.sample_bound
#print axioms Cubic.lag_cost
#print axioms Cubic.line_cost
#print axioms Cubic.Safe.sample_bound
