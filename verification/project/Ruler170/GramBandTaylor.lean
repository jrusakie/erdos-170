module

public import Ruler170.GramBandMoment

/-! Aproximación par de la onda por un polinomio de grado cuatro, uniforme en el centro. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Band
open Ruler170.Forms Ruler170.Spectral
open Ruler170.Stationary (b₀)

def cosFour (x : ℝ) := 1 - x^2/2 + x^4/24

theorem cosFour_error {x : ℝ} (p : |x| ≤ 1) :
    |cos x - cosFour x| ≤ |x|^6 * (7/4320) := by
  have H : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have E := Complex.exp_bound (H.le.trans p) (n := 6) (by decide)
  have f := (Complex.abs_re_le_norm _).trans E
  have b : (∑ j ∈ Finset.range 6, ((x:ℂ)*Complex.I)^j / j.factorial).re = cosFour x := by
    norm_num [Finset.sum_range_succ,Nat.factorial,cosFour,pow_succ,
      Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,b,H] at f
  norm_num [Nat.factorial] at f
  exact f

def amplitude (z t : ℝ) := cutoff * band (cutoff*t) * cos (Ω*t*z)
def evenWave (z s : ℝ) := (wave (z+dx*s) + wave (z-dx*s))/2

theorem amp_cont (z : ℝ) : Continuous (amplitude z) := by
  unfold amplitude
  have := band_cont
  fun_prop

theorem unit_wave (z : ℝ) : wave z = ∫ t in Ioc (-1:ℝ) 1, amplitude z t := by
  have h := window (f := fun t ↦ band t*cos (Spectral.scale t*z))
    (g := fun t ↦ band t*cos (Spectral.scale t*z))
    (fun t l ↦ by rw [band_off _ l,zero_mul]) (fun _ _ ↦ rfl)
  rw [wave,h,window_unit,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold amplitude Ω Spectral.scale
  rw [← mul_assoc (2*π) cutoff t,← mul_assoc]

theorem evenWave_eq (z s : ℝ) :
    evenWave z s = ∫ t in Ioc (-1:ℝ) 1, amplitude z t * cos (stepAngle*t*s) := by
  have h (x : ℝ) : IntegrableOn (amplitude x) (Ioc (-1:ℝ) 1) :=
    (amp_cont x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [evenWave,unit_wave,unit_wave,← integral_add (h _) (h _),div_eq_mul_inv,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  unfold amplitude stepAngle
  rw [mul_add,mul_sub,cos_add,cos_sub,show Ω*dx*t*s = Ω*t*(dx*s) by ring]
  ring

theorem amp_bound (z : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |amplitude z t| ≤ 41*(1-t^2) := by
  rw [amplitude,abs_mul,abs_mul,abs_of_pos cut_pos,abs_of_nonneg (band_nonneg _)]
  exact (mul_le_of_le_one_right (mul_nonneg cut_pos.le (band_nonneg _)) (abs_cos_le_one _)).trans
    (mul_le_mul cut_upper (scaled_band ht) (band_nonneg _) (by norm_num))

theorem point_estimate (z : ℝ) {s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 1) :
    |amplitude z t * (cos (stepAngle*t*s) - cosFour (stepAngle*t*s))| ≤
      41*0.163^6*(7/4320)*s^6 * sixth t := by
  have B : |stepAngle*t*s| ≤ 0.163 * |t| * |s| := by
    rw [abs_mul,abs_mul]
    gcongr
    exact step_bound
  have H : 0.163 * |t| * |s| ≤ 1 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.163)) hs
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e := (cosFour_error (B.trans H)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) B 6) (by norm_num))
  rw [abs_mul]
  refine (mul_le_mul (amp_bound z ht) e (abs_nonneg _)
    ((abs_nonneg _).trans (amp_bound z ht))).trans ?_
  rw [mul_pow,mul_pow,Even.pow_abs (show Even 6 from ⟨3,rfl⟩),
    Even.pow_abs (show Even 6 from ⟨3,rfl⟩),sixth]
  exact le_of_eq (by ring)

def slopeTwo (z t : ℝ) := amplitude z t * (-(stepAngle*t)^2/2)
def slopeFour (z t : ℝ) := amplitude z t * ((stepAngle*t)^4/24)
def coeffTwo (z : ℝ) := ∫ t in Ioc (-1:ℝ) 1, slopeTwo z t
def coeffFour (z : ℝ) := ∫ t in Ioc (-1:ℝ) 1, slopeFour z t
def waveApprox (z s : ℝ) := wave z + coeffTwo z*s^2 + coeffFour z*s^4

theorem small_int {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f (Ioc (-1:ℝ) 1) :=
  h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem approx_eq (z s : ℝ) :
    waveApprox z s = ∫ t in Ioc (-1:ℝ) 1, amplitude z t * cosFour (stepAngle*t*s) := by
  have c := amp_cont z
  have b : Continuous (slopeTwo z) := by unfold slopeTwo; fun_prop
  have d : Continuous (slopeFour z) := by unfold slopeFour; fun_prop
  have j := (small_int b).mul_const (s^2)
  have k := (small_int d).mul_const (s^4)
  have jk : IntegrableOn (fun t ↦ amplitude z t + slopeTwo z t * s^2) (Ioc (-1:ℝ) 1) :=
    (small_int c).add j
  rw [waveApprox,coeffTwo,coeffFour,unit_wave,← integral_mul_const,← integral_mul_const,
    ← integral_add (small_int c) j,← integral_add jk k]
  apply integral_congr_ae
  filter_upwards with t
  unfold slopeTwo slopeFour cosFour
  ring

theorem wave_error (z : ℝ) {s : ℝ} (p : |s| ≤ 2) :
    |evenWave z s - waveApprox z s| ≤ 8e-8 * s^6 := by
  have c := amp_cont z
  have e : Continuous (fun t ↦ amplitude z t * cos (stepAngle*t*s)) := by fun_prop
  have f : Continuous (fun t ↦ amplitude z t * cosFour (stepAngle*t*s)) := by
    unfold cosFour
    fun_prop
  have u : Continuous sixth := by unfold sixth; fun_prop
  rw [evenWave_eq,approx_eq,← integral_sub (small_int e) (small_int f),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((small_int u).const_mul (41*0.163^6*(7/4320)*s^6)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (-1:ℝ)) (b := 1))] with t ht
    rw [Real.norm_eq_abs,← mul_sub]
    exact point_estimate z p (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [integral_const_mul,sixth_mass]
  linarith only [show 0 ≤ s^6 by positivity]

end Ruler170.Wirtinger.Band
open Ruler170.Wirtinger.Band
#check @point_estimate
#print axioms cosFour_error
#print axioms evenWave_eq
#print axioms point_estimate
#check @wave_error
#print axioms wave_error
