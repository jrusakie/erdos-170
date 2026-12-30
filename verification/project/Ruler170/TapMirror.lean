module

public import Ruler170.TapWhole
public import Ruler170.JointRanges

/-! Retardo reflejado y coordenada de suma sin restringirla a Cell. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open IntegerAxes

theorem flip_lag {T : Table} (v : chain knot T.rows = true) {z : ℝ} (hz : 0 ≤ z) :
    tap hyper (fun t ↦ base + T.val |t|) (-z) =
    tap hyper (fun t ↦ base + T.val t) z := by
  rw [tap,tap,← integral_indicator (show MeasurableSet (zone (-z)) from measurableSet_Ioo),
    ← integral_neg_eq_self _ volume,← integral_indicator (show MeasurableSet (zone z) from
      measurableSet_Ioo)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have E : -x ∈ zone (-z) ↔ x ∈ zone z := by simp only [zone,mem_Ioo]; grind
  by_cases m : x ∈ zone z
  · have eq : T.val |x| = T.val x := by
      rcases le_total 0 x with e|e
      · rw [abs_of_nonneg e]
      have h : dx < b₀ := by norm_num [dx,b₀]
      have t : |x| < b₀ := by rw [abs_of_nonpos e]; linarith only [m.1,h,hz]
      rw [(Table.off v (fun k ↦ t.not_ge k.1)).1,
        (Table.off v (fun k ↦ ((le_abs_self x).trans_lt t).not_ge k.1)).1]
    rw [indicator_of_mem (E.mpr m),indicator_of_mem m,abs_neg,eq,portion,portion,
      show -x - -z = -(x-z) by ring,abs_neg]
  rw [indicator_of_notMem (mt E.mp m),indicator_of_notMem m]

def delay (n : ℕ) := ((n:ℝ)-163)*dx

theorem delay_eq (d : Cell) : level 0 d - 2*b₀ = delay d.val := by
  rw [sum_coord,Spectral.origin,delay,Fin.val_zero,Nat.cast_zero]
  ring

theorem anti_eq (m : ℕ) : antiCoord m = 2*b₀ + delay m := by
  unfold antiCoord Spectral.origin delay
  ring

theorem xi_eq (r : ℤ) (v : chain knot (phi r).rows = true) (d : Cell) :
    (plan chosenTable).xi (r/10000) d = exp (-2*delay d.val) *
      tap hyper (fun t ↦ base + (phi r).val t) (d.val*dx) := by
  let A := plan chosenTable
  have E : (fun s ↦ even A.V s + (r/10000:ℝ)*even A.Y s) =
      fun s ↦ base + (phi r).val |s| := funext (phi_eq r)
  have L : Band.lag 0 d = -(d.val*dx) := by
    rw [Band.lag,Fin.val_zero,Nat.cast_zero,zero_sub,neg_mul]
  have P : 0 ≤ (d.val:ℝ)*dx := mul_nonneg (Nat.cast_nonneg _) dx_pos.le
  rw [Plan.xi,Plan.diag,delay_eq,L,← tap_affine (even_good A.V) (even_good A.Y),
    E,flip_lag v P]

theorem antiTap_eq (r : ℤ) (m : ℕ) :
    (plan chosenTable).antiTap (r/10000) m =
      tap hyper (fun t ↦ 0 + (eta r).val t) (2*b₀ + delay m) := by
  let A := plan chosenTable
  have E : (fun s ↦ A.H.val s + (r/10000:ℝ)*A.P.val s) = (eta r).val := funext (line_eq r)
  simp only [Plan.antiTap,zero_add,anti_eq]
  rw [← tap_affine (Borel.good A.H) (Borel.good A.P),E]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.flip_lag
#check @Cubic.xi_eq
#check @Cubic.antiTap_eq
#print axioms Cubic.flip_lag
#print axioms Cubic.xi_eq
#print axioms Cubic.antiTap_eq
