module

public import Variational
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # A rational finite scan for the limit of the original restricted minimum -/

namespace SparseRulers.IntegerSeries

open Finset MeasureTheory Filter Topology
open Reference

def low {m d : ℕ} (i : Fin (m-d)) : Fin m :=
  ⟨i, i.isLt.trans_le (Nat.sub_le ..)⟩

def high {m d : ℕ} (i : Fin (m-d)) : Fin m :=
  ⟨i+d, by have := i.isLt; omega⟩

/-- The weighted count of the ordinary lag d inside m sites. -/
def row {m : ℕ} {R : Type*} [AddCommMonoid R] [Mul R] (a : Fin m → R) (d : ℕ) : R :=
  ∑ i : Fin (m-d), a (low i) * a (high i)

abbrev Copies {m : ℕ} (a : Fin m → ℕ) := (i : Fin m) × Fin (a i)

private theorem row_le_pairs {m : ℕ} (a : Fin m → ℕ) (d : ℕ) :
    row a d ≤ Histogram.multiplicity (fun p : Copies a ↦ p.1.val) (d:ℤ) := by
  classical
  let S := univ.filter (fun p : Copies a × Copies a ↦ (p.1.1.val:ℤ)-p.2.1.val=(d:ℤ))
  let D := (i : Fin (m-d)) × (Fin (a (low i)) × Fin (a (high i)))
  let f (p : D) : S := ⟨(⟨high p.1,p.2.2⟩, ⟨low p.1,p.2.1⟩),
    mem_filter.mpr ⟨mem_univ _, by simp [high,low]⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨i,x,y⟩ ⟨i',x',y'⟩ he
    have hi : i=i' := Fin.ext (congrArg (fun s : S ↦ s.val.2.1.val) he)
    subst i'
    have hx : x=x' := Fin.ext (congrArg (fun s : S ↦ s.val.2.2.val) he)
    have hy : y=y' := Fin.ext (congrArg (fun s : S ↦ s.val.1.2.val) he)
    simp [hx,hy]
  have hc := Fintype.card_le_of_injective f hf
  simpa only [D,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    S,row,Histogram.multiplicity] using hc

/-- Zero may be included in the scan, since the zero-lag sum dominates each positive one. -/
def score {m : ℕ} (k : ℕ) (a : Fin m → ℕ) : ℕ :=
  (range (k+1)).inf' nonempty_range_add_one (row a)

/-- The finite maximum over all weak compositions of K. -/
noncomputable def best (m k K : ℕ) : ℕ :=
  (piAntidiag (univ : Finset (Fin m)) K).sup (score k)

/-- Round upwards coordinatewise, then assign the remaining units to site zero. -/
theorem round_up {m K : ℕ} (hm : 0 < m) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ (K:ℝ)-m) :
    ∃ a ∈ piAntidiag (univ : Finset (Fin m)) K, ∀ i, w i ≤ (a i:ℝ) := by
  classical
  let u (i : Fin m) := ⌈w i⌉₊
  let s := ∑ i, u i
  have hsum : (s:ℝ) ≤ K := by
    calc
      (s:ℝ) = ∑ i, (u i:ℝ) := by simp [s]
      _ ≤ ∑ i, (w i+1) := sum_le_sum fun i _ ↦ (Nat.ceil_lt_add_one (hw i)).le
      _ ≤ K := by rw [sum_add_distrib]; simpa using (show (∑ i, w i)+(m:ℝ) ≤ K by linarith)
  have hsK : s ≤ K := by exact_mod_cast hsum
  let z : Fin m := ⟨0,hm⟩
  let a (i : Fin m) := u i + if i=z then K-s else 0
  refine ⟨a,?_,fun i ↦ (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right (u i) _))⟩
  simp only [mem_piAntidiag, mem_univ, imp_true_iff, and_true, a, sum_add_distrib]
  simpa only [sum_ite_eq',mem_univ,if_true, ← (show ∑ i, u i=s from rfl)] using
    (show (∑ i, u i)+(K-s)=K by dsimp only [s] at *; omega)

/-- Convert the best score of a nonempty finite scan to a bound on the ruler constant. -/
theorem scan_measure {m k K : ℕ} (hm : 0 < m) (hk : k < m)
    (hne : (piAntidiag (univ : Finset (Fin m)) K).Nonempty) (hq : 0 < best m k K) :
    rulerConstant ≤ K/Real.sqrt ((m:ℝ)*best m k K) + 2*Real.sqrt (1-(k:ℝ)/m) := by
  classical
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ hne (score k)
  change best m k K=score k a at he
  let f (p : Copies a) := p.1.val
  have hp (d : ℕ) (hd : d ≤ k) : best m k K ≤ Histogram.multiplicity f (d:ℤ) := by
    rw [he]
    exact (inf'_le (row a) (mem_range.mpr (Nat.lt_succ_of_le hd))).trans (row_le_pairs a d)
  have hs (d : ℤ) (h₁ : -(k:ℤ) ≤ d) (h₂ : d ≤ k) : best m k K ≤ Histogram.multiplicity f d := by
    cases d with
    | ofNat d => exact hp d (Int.ofNat_le.mp h₂)
    | negSucc d =>
      change best m k K ≤ Histogram.multiplicity f (-((d+1:ℕ):ℤ))
      rw [Histogram.multiplicity_neg]
      exact hp _ (by omega)
  obtain ⟨μ,hi,hf,hc⟩ := Histogram.grid_measure hm hk hq f (fun i ↦ i.1.isLt) hs
  have card : Fintype.card (Copies a)=K := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using (mem_piAntidiag.mp ha).1
  rw [card] at hc
  exact (rulerConstant_le_mass μ hf).trans hc

private theorem cube_large {t : ℕ} (ht : 2 ≤ t) : 2*t ≤ t^3 := by
  have hh : 2 ≤ t^2 := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left ht 2)
  simpa only [pow_succ] using Nat.mul_le_mul_right t hh

/-- The coefficient is a quotient of explicitly specified nonnegative integers. -/
noncomputable def coefficient (t : ℕ) : ℝ :=
  (t:ℝ)^3 * best (t^3) (t^3-2*t+1) (t^4) / (t:ℝ)^8

private theorem rounded_floor {t : ℕ} (ht : 2 ≤ t) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : Feasible μ) :
    (1-1/(t:ℝ))^2/(1+1/(t:ℝ)) ≤ coefficient t * (μ.real (Set.Icc 0 1))^2 := by
  classical
  let m := t^3
  let s := m-t
  let K := t^4
  let k := m-2*t+1
  let M := μ.real (Set.Icc 0 1)
  have hmt : 2*t ≤ m := cube_large ht
  have hsm : s+t=m := by dsimp [s]; omega
  have hs₀ : 0 < s := by dsimp [s]; omega
  have hT : (1:ℝ)<t := by exact_mod_cast (by omega : 1<t)
  have hM : 0 < M := (by norm_num : (0:ℝ)<1).trans_le (one_le_rulerConstant.trans (rulerConstant_le_mass μ hf))
  have hmK : m < K := by
    dsimp [K,m]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  let u := ((K:ℝ)-m)/((t:ℝ)*M)
  have hu : 0 < u := div_pos (sub_pos.mpr (by exact_mod_cast hmK)) (mul_pos (by linarith) hM)
  obtain ⟨w,hw,hmass,hcorr⟩ := MeasureGrid.window_masses μ hf hs₀ (by omega : 0<t)
  rw [hsm] at hmass hcorr
  have htotal : ∑ i : Fin m, u*w i ≤ (K:ℝ)-m := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range w m]
    apply (mul_le_mul_of_nonneg_left hmass hu.le).trans_eq
    change ((K:ℝ)-m)/((t:ℝ)*M)*((t:ℝ)*M)=(K:ℝ)-m
    exact div_mul_cancel₀ _ (mul_pos (by linarith) hM).ne'
  obtain ⟨a,ha,hwa⟩ := round_up (m := m) (by omega) (fun i ↦ u*w i)
    (fun i ↦ mul_nonneg hu.le (hw i).1) htotal
  obtain ⟨d,hd,hmin⟩ := exists_mem_eq_inf' (s := range (k+1)) nonempty_range_add_one (row a)
  have hd' := mem_range.mp hd
  have hh := hcorr d (by dsimp only [k,s] at *; omega)
  have lower : u^2*((t:ℝ)*(t-1)/s) ≤ (best m k K:ℝ) := by
    calc
      _ ≤ u^2*(∑ i : Fin (m-d), w i*w (i+d)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ w i*w (i+d))]
        exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = ∑ i : Fin (m-d), (u*w i)*(u*w (i+d)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin (m-d), (a (low i):ℝ)*(a (high i):ℝ) :=
        sum_le_sum fun i _ ↦ mul_le_mul (hwa (low i)) (hwa (high i))
          (mul_nonneg hu.le (hw _).1) (Nat.cast_nonneg _)
      _ = ((row a d:ℕ):ℝ) := by simp only [row,Nat.cast_sum,Nat.cast_mul]
      _ ≤ best m k K := by
        have h : row a d ≤ best m k K := hmin ▸ (le_sup (f := score k) ha)
        exact_mod_cast h
  have hs' : (s:ℝ)=(t:ℝ)^3-t := by simp [s,m,Nat.cast_sub (by omega : t≤m)]
  have he : (1-1/(t:ℝ))^2/(1+1/(t:ℝ)) =
      ((m:ℝ)*(u^2*((t:ℝ)*(t-1)/s))/(t:ℝ)^8)*M^2 := by
    rw [hs',show (t:ℝ)^3-t=(t:ℝ)*(t-1)*(t+1) by ring]; dsimp [u,m,K]; push_cast
    field_simp [(sub_pos.mpr hT).ne']
  rw [he]
  have fin := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) m))
    (show 0≤(t:ℝ)^8 by positivity)) (sq_nonneg M)
  simpa only [m,k,K,coefficient,Nat.cast_pow] using fin

/-- Both inequalities apply to the limit of the reference minimum over all spans. -/
theorem coefficient_bounds {t : ℕ} (ht : 2 ≤ t) :
    0 < coefficient t ∧
    Real.sqrt (((1-1/(t:ℝ))^2/(1+1/(t:ℝ)))/coefficient t) ≤ rulerConstant ∧
    rulerConstant ≤ 1/Real.sqrt (coefficient t)+2*Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3) := by
  let m := t^3
  let k := m-2*t+1
  let K := t^4
  let b := best m k K
  have hmt : 2*t ≤ m := cube_large ht
  have hT : (1:ℝ)<t := by exact_mod_cast (by omega : 1<t)
  let a := (1-1/(t:ℝ))^2/(1+1/(t:ℝ))
  have ha : 0 < a := by
    have hp := sub_pos.mpr ((div_lt_one (by linarith : 0 < (t:ℝ))).mpr hT)
    exact div_pos (sq_pos_of_pos hp) (by positivity)
  obtain ⟨μ,hi,hf,_⟩ := exists_nearby_feasible (by norm_num : (0:ℝ)<1)
  have hz : 0 < coefficient t := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)))
      (ha.trans_le (rounded_floor ht μ hf))
  refine ⟨hz,?_,?_⟩
  · rw [rulerConstant_eq_inf]
    refine le_csInf (show feasibleMasses.Nonempty from ⟨_,μ,hi,hf,rfl⟩) ?_
    rintro _ ⟨ν,hn,hv,rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨measureReal_nonneg,(div_le_iff₀ hz).mpr (by
      simpa only [mul_comm] using rounded_floor ht ν hv)⟩
  · have hb : 0 < b := by
      by_contra! hn
      rw [show coefficient t=(t:ℝ)^3*(b:ℝ)/(t:ℝ)^8 from rfl, Nat.eq_zero_of_le_zero hn] at hz
      simp at hz
    have hne : (piAntidiag (univ : Finset (Fin m)) K).Nonempty := by
      refine ⟨fun _ ↦ t,?_⟩
      simp [m,K,pow_succ]
    have hc := scan_measure (by omega : 0<m) (by dsimp [k]; omega : k<m) hne hb
    have hfm : (m:ℝ)=(t:ℝ)^3 := by simp [m]
    have hfk : (k:ℝ)=(t:ℝ)^3-2*t+1 := by simp [k,hfm,Nat.cast_sub hmt]
    have band : 1-(k:ℝ)/m=(2*(t:ℝ)-1)/(t:ℝ)^3 := by rw [hfk,hfm]; field_simp; ring
    have hr : Real.sqrt (coefficient t) = Real.sqrt ((m:ℝ)*b)/(t:ℝ)^4 := by
      change Real.sqrt ((t:ℝ)^3*(b:ℝ)/(t:ℝ)^8)=_
      rw [hfm,show (t:ℝ)^8=((t:ℝ)^4)^2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    rw [band] at hc
    rw [hr, one_div_div]
    simpa only [K,Nat.cast_pow] using hc

private theorem coefficient_error {t : ℕ} (ht : 6 ≤ t) :
    |coefficient t-1/rulerConstant^2| ≤ 18/(t:ℝ) := by
  obtain ⟨hz,hlo,hup⟩ := coefficient_bounds (by omega : 2 ≤ t)
  let z := Real.sqrt (coefficient t)
  let c := rulerConstant
  have hp : 0<z := Real.sqrt_pos.mpr hz
  have he : z^2=coefficient t := Real.sq_sqrt hz.le
  have hc : 1≤c := one_le_rulerConstant
  have hc2 : 1≤c^2 := by nlinarith only [hc,sq_nonneg (c-1)]
  have ht' : (6:ℝ)≤t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have hband : 2*Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3) ≤ 3/(t:ℝ) := by
    have h : Real.sqrt ((2*(t:ℝ)-1)/(t:ℝ)^3) ≤ (3/2)/(t:ℝ) := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      field_simp
      nlinarith
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hupper : c ≤ 1/z+3/(t:ℝ) := hup.trans (add_le_add_right hband _)
  have hhalf : 3/(t:ℝ) ≤ 1/2 := by rw [div_le_iff₀ ht0]; linarith
  have h2 : z≤2 := by
    have : (1/2:ℝ) ≤ 1/z := by linarith only [hc,hupper,hhalf]
    have := (le_div_iff₀ hp).mp this
    linarith
  have hmul : c*z ≤ 1+6/(t:ℝ) := by
    have hh := (le_div_iff₀ hp).mp (show c-3/(t:ℝ) ≤ 1/z by linarith only [hupper])
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3/(t:ℝ))
    rw [sub_mul] at hh
    rw [show 6/(t:ℝ)=3/(t:ℝ)*2 by ring]
    linarith only [hh,h2']
  have top : c^2*coefficient t ≤ 1+18/(t:ℝ) := by
    rw [← he, ← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) hmul 2).trans
    field_simp
    nlinarith
  have hlo' := (div_le_iff₀ hz).mp (Real.sqrt_le_iff.mp hlo).2
  have bot : 1-3/(t:ℝ) ≤ c^2*coefficient t := by
    apply le_trans _ hlo'
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith
  change |coefficient t-1/c^2| ≤ _
  have hdiv : 1/c^2*c^2=1 := div_mul_cancel₀ _ (by positivity)
  apply abs_sub_le_iff.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 18/(t:ℝ) by positivity)
    apply (mul_le_mul_iff_left₀ (show 0<c^2 by positivity)).mp
    rw [sub_mul,hdiv]
    linarith only [top,h]
  · have h := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 18/(t:ℝ) by positivity)
    apply (mul_le_mul_iff_left₀ (show 0<c^2 by positivity)).mp
    rw [sub_mul,hdiv]
    linarith only [bot,h,show 3/(t:ℝ) ≤ 18/(t:ℝ) by gcongr; norm_num]

/-- The dyadic differences of rational scan coefficients sum absolutely to the inverse
squared ruler constant, after the initial term at t=2. -/
theorem rational_series :
    HasSum (fun j : ℕ ↦ coefficient (2^(j+2))-coefficient (2^(j+1)))
      (1/rulerConstant^2-coefficient 2) := by
  let e (j : ℕ) := coefficient (2^(j+1))-1/rulerConstant^2
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left 9
  have hs : Summable e := by
    apply hg.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with j hj
    have ht : 6 ≤ 2^(j+1) := (by decide : 6≤2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply (coefficient_error ht).trans_eq
    push_cast
    rw [one_div_pow, pow_succ]
    field_simp
    norm_num
  exact hasSum_differences (u := fun j ↦ coefficient (2^(j+1))) hs

/-- The limit asked for in the pinned problem, with an independently defined series. -/
theorem ruler_minimum_series :
    Tendsto (fun N : ℕ ↦ (F N:ℝ)/Real.sqrt N) atTop
      (𝓝 (1/Real.sqrt (coefficient 2 + ∑' j : ℕ,
        (coefficient (2^(j+2))-coefficient (2^(j+1)))))) :=
  tendsto_ruler_of_hasSum (fun j ↦ coefficient (2^(j+1))) rational_series

end SparseRulers.IntegerSeries

#print axioms SparseRulers.IntegerSeries.coefficient_bounds
#print axioms SparseRulers.IntegerSeries.ruler_minimum_series
