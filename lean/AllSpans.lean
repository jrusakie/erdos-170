module

public import DensePeriods
public import RulerMinimum

@[expose] public section

/-! # Convergence of the actual restricted minimum at all integer spans -/

namespace SparseRulers.Reference

open Finset Filter Topology

private theorem lift_and_cap {s b N : ℕ} (hs : 0 < s) [NeZero b] (hfit : (s+1)*b ≤ N)
    (A : Finset ℕ) (hA : IsRuler s A) (P : CyclicBasis b) :
    F N ≤ A.card*P.points.card + 2*((N-s*b).sqrt+1) := by
  classical
  have hb := NeZero.pos b
  have hsb : 0 < s*b := Nat.mul_pos hs hb
  have hN : 0 < N := hsb.trans_le ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hfit)
  let tail := N-s*b
  let l := tail.sqrt+1
  have hl : 0 < l := Nat.succ_pos _
  let body := (A ×ˢ P.points).image fun z ↦ z.1*b+z.2.val
  let anchors := (range (tail/l+1)).image fun i ↦ N-i*l
  let B := (body ∪ range l) ∪ anchors
  have mem_body {i x} (hi : i ∈ A) (hx : x ∈ P.points) : i*b+x.val ∈ B :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(i,x),mem_product.mpr ⟨hi,hx⟩,rfl⟩))
  have hB : IsRuler N B := by
    constructor
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · obtain ⟨⟨j,p⟩,hj,rfl⟩ := mem_image.mp hi
          have h1 := Nat.mul_le_mul_right b (hA.1 j (mem_product.mp hj).1)
          have h2 := p.val_lt
          change j*b+p.val ≤ N
          rw [Nat.add_mul,one_mul] at hfit
          omega
        · have h1 := mem_range.mp hi
          have h2 := Nat.sqrt_le_self tail
          dsimp only [l,tail] at *
          omega
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
        exact Nat.sub_le ..
    · intro d hd hdN
      by_cases hinter : d ≤ s*b
      · let j := d/b
        let r := d%b
        have hr : r < b := Nat.mod_lt _ hb
        have hsplit : j*b+r=d := by dsimp [j,r]; rw [Nat.mul_comm, Nat.div_add_mod]
        obtain ⟨c,hc,hzero,x,hx,y,hy,hxy⟩ := P.digit_witness hr
        have hj : j+c ≤ s := by
          by_cases h : r=0
          · rw [hzero h, Nat.add_zero]
            exact Nat.le_of_mul_le_mul_right (by omega : j*b ≤ s*b) hb
          · have hj' : j < s := Nat.lt_of_mul_lt_mul_right (by omega : j*b < s*b)
            omega
        have existsPair : ∃ a ∈ A, a+(j+c) ∈ A := by
          rcases Nat.eq_zero_or_pos (j+c) with hz | hp
          · obtain ⟨a,ha,_⟩ := hA.2 s hs le_rfl
            exact ⟨a,ha,by simpa [hz]⟩
          · exact hA.2 _ hp hj
        obtain ⟨a,ha,ha'⟩ := existsPair
        refine ⟨_,mem_body ha hy,?_⟩
        have he : a*b+y.val+d=(a+(j+c))*b+x.val := by
          have he' : (a:ℤ)*b+y.val+d=(a+(j+c):ℤ)*b+x.val := by
            have hs' : (j:ℤ)*b+r=d := by exact_mod_cast hsplit
            linear_combination -hxy-hs'
          exact_mod_cast he'
        rw [he]
        exact mem_body ha' hx
      · let z := N-d
        let i := z/l
        let w := z%l
        have hi : i ≤ tail/l := Nat.div_le_div_right (show z ≤ tail by dsimp [z,tail]; omega)
        have hw : w < l := Nat.mod_lt _ hl
        have hz : i*l+w=z := by dsimp [i,w]; rw [Nat.mul_comm, Nat.div_add_mod]
        refine ⟨w, mem_union_left _ (mem_union_right _ (mem_range.mpr hw)), mem_union_right _ ?_⟩
        apply mem_image.mpr
        exact ⟨i, mem_range.mpr (by omega), by dsimp [z] at hz; omega⟩
  apply (F_le_card hN hB).trans
  have hbcard : body.card ≤ A.card*P.points.card := card_image_le.trans_eq (card_product ..)
  have ha : anchors.card ≤ l := by
    apply card_image_le.trans
    rw [card_range]
    exact (Nat.div_lt_iff_lt_mul hl).mpr (Nat.lt_succ_sqrt tail)
  have h := (card_union_le (body ∪ range l) anchors).trans
    (Nat.add_le_add ((card_union_le body (range l)).trans (Nat.add_le_add_right hbcard _)) ha)
  simpa [B,l,tail,two_mul,Nat.add_assoc] using h

/-- A fixed complete seed bounds the asymptotic mark count for every sufficiently large span.
The absolute additive constant suffices for convergence as the seed size grows. -/
theorem eventually_product {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (hA : IsRuler s A) :
    ∀ᶠ N : ℕ in atTop, (F N : ℝ) / Real.sqrt N ≤ (A.card+7) / Real.sqrt s := by
  let η : ℝ := 1 / ((A.card:ℝ)+s+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp (CyclicBasis.dense_periods hη)
  filter_upwards [eventually_ge_atTop (max ((s+1)*L) ((s+1)^2))] with N hN
  have hlarge := (le_max_right ..).trans hN
  let X := N/(s+1)
  have hX : L ≤ X := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    simpa [mul_comm] using (le_max_left ..).trans hN)
  obtain ⟨b,hb,hbX,hXb,P,hP⟩ := hL X hX
  have : NeZero b := ⟨hb.ne'⟩
  have hfit : (s+1)*b ≤ N := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hbX
  have hlower : N < (s+1)*(X+1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self X)
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hnR : (0:ℝ) < N := by exact_mod_cast (by positivity : 0 < (s+1)^2) |>.trans_le hlarge
  have hfitR : ((s:ℝ)+1)*b ≤ N := by exact_mod_cast hfit
  have hlowR : (N:ℝ) < ((s:ℝ)+1)*(X+1) := by exact_mod_cast hlower
  have hη₁ : ((s:ℝ)+1)*η ≤ 1 := by
    dsimp [η]; rw [mul_one_div, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hη₂ : (A.card:ℝ)*η ≤ 1 := by
    dsimp [η]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  have htail : ((N-s*b : ℕ):ℝ) ≤ 2*b+(s:ℝ)+1 := by
    rw [Nat.cast_sub ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hfit), Nat.cast_mul]
    nlinarith only [hlowR,mul_le_mul_of_nonneg_left hXb (by positivity : 0 ≤ (s:ℝ)+1),
      mul_le_mul_of_nonneg_right hη₁ (Nat.cast_nonneg (α := ℝ) b)]
  have hsN : (s:ℝ)*((s:ℝ)+1) ≤ N := by
    have hh : ((s:ℝ)+1)^2 ≤ N := by exact_mod_cast hlarge
    nlinarith only [hh,hsR]
  have hbs : Real.sqrt b * Real.sqrt s ≤ Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hfitR,Nat.cast_nonneg (α := ℝ) b])
  have hl : ((((N-s*b).sqrt:ℕ):ℝ)*Real.sqrt s) ≤ 2*Real.sqrt N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hsR.le, Real.sq_sqrt hnR.le]
    have hn : (((N-s*b).sqrt:ℕ):ℝ)^2 ≤ ((N-s*b : ℕ):ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (N-s*b))
    nlinarith only [mul_le_mul_of_nonneg_right (hn.trans htail) hsR.le,
      hsN,hfitR,Nat.cast_nonneg (α := ℝ) b,hnR]
  have hsn : Real.sqrt s ≤ Real.sqrt N := Real.sqrt_le_sqrt (by nlinarith only [hsN,sq_nonneg (s:ℝ)])
  have hcount : (F N:ℝ) ≤ A.card*(P.points.card:ℝ) + 2*(((N-s*b).sqrt:ℕ)+1) := by
    exact_mod_cast lift_and_cap hs hfit A hA P
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hnR) (Real.sqrt_pos.mpr hsR)).mpr
  have hbody : (A.card:ℝ)*P.points.card*Real.sqrt s ≤ (A.card+1)*Real.sqrt N := by
    calc
      _ ≤ (A.card:ℝ)*((1+η)*Real.sqrt b)*Real.sqrt s := by gcongr
      _ = ((A.card:ℝ)*(1+η))*(Real.sqrt b*Real.sqrt s) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hη₂]) hbs (by positivity) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg s), hbody, hl, hsn]

noncomputable def seedCosts : Set ℝ := Set.range fun n : ℕ ↦
  ((F (n+1):ℝ)+7)/Real.sqrt ((n+1:ℕ):ℝ)

/-- The all-span coefficient of the original restricted minimum. -/
noncomputable def rulerConstant : ℝ := sInf seedCosts

private theorem seed_mem {N : ℕ} (hN : 0 < N) : ((F N:ℝ)+7)/Real.sqrt N ∈ seedCosts :=
  ⟨N-1, by simp [Nat.sub_add_cancel hN]⟩

private theorem seed_lower : ∀ x ∈ seedCosts, (1:ℝ) ≤ x := by
  rintro _ ⟨n,rfl⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  have hh : Real.sqrt ((n+1:ℕ):ℝ) ≤ F (n+1) := (Real.sqrt_le_iff).mpr
    ⟨by positivity, by exact_mod_cast span_le_F_sq (n+1)⟩
  linarith

theorem one_le_rulerConstant : 1 ≤ rulerConstant :=
  le_csInf (Set.range_nonempty _) seed_lower

private theorem sqrt_grows : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨K,hK⟩ := exists_nat_ge (y^2)
  filter_upwards [eventually_ge_atTop K] with n hn
  by_cases hy : 0 ≤ y
  · exact (Real.le_sqrt hy (by positivity)).mpr (hK.trans (Nat.cast_le.mpr hn))
  · exact (le_of_not_ge hy).trans (Real.sqrt_nonneg _)

/-- Convergence at all spans. The finite additive cost in the product estimate vanishes
along large seeds. -/
theorem tendsto_ruler_minimum :
    Tendsto (fun N : ℕ ↦ (F N : ℝ)/Real.sqrt N) atTop (𝓝 rulerConstant) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : ∀ᶠ N : ℕ in atTop, 7/Real.sqrt N < rulerConstant-a :=
      (sqrt_grows.const_div_atTop 7).eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [he, eventually_ge_atTop 1] with N hN hpos
    have hh : rulerConstant ≤ ((F N:ℝ)+7)/Real.sqrt N := csInf_le ⟨1,seed_lower⟩ (seed_mem hpos)
    rw [add_div] at hh
    linarith only [hh,hN]
  · intro a ha
    obtain ⟨_,⟨n,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (s := seedCosts) (Set.range_nonempty _) ha
    obtain ⟨A,hA,hF⟩ := minimizer (n+1)
    filter_upwards [eventually_product (Nat.succ_pos n) A hA] with N hN using
      (by rwa [hF] at hN : (F N:ℝ)/Real.sqrt N ≤ ((F (n+1):ℝ)+7)/Real.sqrt ((n+1:ℕ):ℝ)).trans_lt hlt

/-- Every feasible mass bounds the all-span limit of the original minimum. -/
theorem rulerConstant_le_mass (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
    (hμ : Feasible μ) : rulerConstant ≤ μ.real (Set.Icc 0 1) := by
  by_contra! h
  obtain ⟨v,hMv,hvc⟩ := exists_between h
  have hM := MeasureTheory.measureReal_nonneg (μ := μ) (s := Set.Icc 0 1)
  have hv : 0 < v := hM.trans_lt hMv
  have he : 0 < v^2-(μ.real (Set.Icc 0 1))^2 := by nlinarith only [sq_lt_sq' (by linarith) hMv]
  obtain ⟨L,hL⟩ := eventually_atTop.mp (tendsto_ruler_minimum.eventually_const_lt hvc)
  obtain ⟨N,hN,hcost⟩ := feasible_cost μ hμ he L
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hh := (lt_div_iff₀ (Real.sqrt_pos.mpr hn)).mp (hL N hN.le)
  have hsq := (sq_lt_sq₀ (mul_nonneg hv.le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)).mpr hh
  rw [mul_pow,Real.sq_sqrt hn.le] at hsq
  nlinarith only [hcost,hsq]

/-- Summable approximation errors give an absolutely summable telescoping series. -/
theorem hasSum_differences {u : ℕ → ℝ} {a : ℝ} (hs : Summable fun j ↦ u j-a) :
    HasSum (fun j ↦ u (j+1)-u j) (a-u 0) := by
  let e (j : ℕ) := u j-a
  have ht : Summable (fun j : ℕ ↦ e (j+1)) := hs.comp_injective (fun _ _ he ↦ Nat.add_right_cancel he)
  have equal : (∑' j : ℕ, e (j+1)) - ∑' j : ℕ, e j = -e 0 := by
    rw [(show Summable e from hs).tsum_eq_zero_add]
    ring
  have h := ht.hasSum.sub (show Summable e from hs).hasSum
  rw [equal] at h
  convert h using 1
  · ext j; exact (sub_sub_sub_cancel_right ..).symm
  · simp [e]

theorem tendsto_ruler_of_hasSum (u : ℕ → ℝ)
    (h : HasSum (fun j ↦ u (j+1)-u j) (1/rulerConstant^2-u 0)) :
    Tendsto (fun N : ℕ ↦ (F N:ℝ)/Real.sqrt N) atTop (𝓝 (1/Real.sqrt (u 0+∑' j, (u (j+1)-u j)))) := by
  have hc : 0<rulerConstant := lt_of_lt_of_le (by norm_num) one_le_rulerConstant
  rw [h.tsum_eq, add_sub_cancel, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hc.le, one_div_div]
  simpa only [div_one] using tendsto_ruler_minimum

end SparseRulers.Reference

#print axioms SparseRulers.Reference.tendsto_ruler_minimum
#print axioms SparseRulers.Reference.rulerConstant_le_mass
