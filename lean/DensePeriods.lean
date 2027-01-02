module

public import SparseRulers.CyclicBasis
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # Nearly optimal cyclic digits at a dense sequence of periods

A short block of nearby primes provides a finite set of scale factors. Tensoring
their cyclic bases fills a fixed multiplicative interval, and Bertrand's postulate
locates the remaining large factor. This supplies the all-span product under the
project's pinned dependencies.
-/

namespace SparseRulers.CyclicBasis

open Finset Filter Topology

theorem eighth_block (p : ℕ) : ∃ j : ℕ, j^8 ≤ p ∧ p < (j+1)^8 := by
  have hh : ∃ j : ℕ, p < (j+1)^8 :=
    ⟨p, (Nat.lt_succ_self p).trans_le (Nat.le_self_pow (by decide) (p+1))⟩
  let j := Nat.find hh
  refine ⟨j, ?_, Nat.find_spec hh⟩
  cases e : j with
  | zero => simp
  | succ k =>
    have he : k < Nat.find hh := by change k < j; omega
    exact Nat.le_of_not_gt (Nat.find_min hh he)

noncomputable def block (p : ℕ) : ℕ := (eighth_block p).choose

private theorem block_bounds (p : ℕ) : (block p)^8 ≤ p ∧ p < (block p+1)^8 :=
  (eighth_block p).choose_spec

/-- Some arbitrarily large block contains primes whose relative separation tends to zero
yet whose absolute separation is large enough to allow repeated products. -/
theorem separated_primes (L : ℕ) : ∃ j ≥ L, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    j^8 ≤ p ∧ p+j^6 ≤ q ∧ q < (j+1)^8 := by
  classical
  by_contra! h
  obtain ⟨N, hN⟩ := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).nat_tsum_vanishing
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  let J := max N (max L 2)
  have hJN : N ≤ J := le_max_left ..
  have hJL : L ≤ J := (le_max_left ..).trans (le_max_right ..)
  have hJ0 : 2 ≤ J := (le_max_right ..).trans (le_max_right ..)
  let P := (4 ^ ((J^8).primesBelow.card+1)).succ.primesBelow \ (J^8).primesBelow
  have hp {p} (hp : p ∈ P) : p.Prime ∧ J^8 ≤ p := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hp
    exact ⟨(Nat.mem_primesBelow.mp hy).2, le_of_not_gt fun hlt ↦
      hn (Nat.mem_primesBelow.mpr ⟨hlt,(Nat.mem_primesBelow.mp hy).2⟩)⟩
  let S := P.image block
  have hj {j} (hj : j ∈ S) : J ≤ j := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hj
    by_contra! hc
    have hle : (block p+1)^8 ≤ J^8 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hc) 8
    have := (block_bounds p).2
    have := (hp hp').2
    omega
  let parts (j : ℕ) := P.filter (fun p ↦ block p = j)
  have number (j : ℕ) (hs : j ∈ S) : (parts j).card ≤ j^6 := by
    obtain hem | hne := (parts j).eq_empty_or_nonempty
    · simp [hem]
    let a := (parts j).min' hne
    have ha := mem_filter.mp ((parts j).min'_mem hne)
    have hL' := hJL.trans (hj hs)
    have hlow : j^8 ≤ a := ha.2 ▸ (block_bounds a).1
    have hsub : parts j ⊆ Ico a (a+j^6) := by
      intro b hb
      have hb' := mem_filter.mp hb
      have hup : b < (j+1)^8 := hb'.2 ▸ (block_bounds b).2
      exact mem_Ico.mpr ⟨min'_le _ _ hb, lt_of_not_ge fun hz ↦
        (not_le_of_gt hup) (h j hL' a b (hp ha.1).1 (hp hb'.1).1 hlow hz)⟩
    simpa using card_le_card hsub
  have fiber j (hs : j ∈ S) : (∑ p ∈ parts j, 1/(p:ℝ)) ≤ 1/(j:ℝ)^2 := by
    have hj0 : 0 < (j:ℝ) := by exact_mod_cast (by have := hj hs; omega : 0 < j)
    calc
      _ ≤ ∑ _p ∈ parts j, 1/(j:ℝ)^8 := sum_le_sum fun p hmem ↦ by
        apply one_div_le_one_div_of_le (by positivity)
        have he := (mem_filter.mp hmem).2
        exact_mod_cast he ▸ (block_bounds p).1
      _ ≤ (j:ℝ)^6*(1/(j:ℝ)^8) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast number j hs) (by positivity)
      _ = _ := by field_simp
  have hh : 1/2 ≤ ∑ j ∈ S, 1/(j:ℝ)^2 := by
    apply (one_half_le_sum_primes_ge_one_div (J^8)).trans
    rw [← sum_fiberwise_of_maps_to (fun p (hm : p ∈ P) ↦ show block p ∈ S from mem_image_of_mem _ hm)]
    exact sum_le_sum fiber
  have ht := hN (S : Set ℕ) (fun j hjs ↦ hJN.trans (hj hjs))
  have hsum : (∑' j : (S : Set ℕ), 1/(j.val:ℝ)^2) = ∑ j ∈ S, 1/(j:ℝ)^2 := by
    rw [tsum_fintype, ← sum_attach S]
    rfl
  exact (not_lt_of_ge hh) (by simpa only [Set.mem_Iio, hsum] using ht)

def Cheap (b : ℕ) (c : ℝ) : Prop :=
  ∃ S : CyclicBasis b, (S.points.card : ℝ) ≤ c * Real.sqrt b

private theorem representative {b : ℕ} [NeZero b] (S : CyclicBasis b) (r : ℤ) :
    ∃ x ∈ S.points, ∃ y ∈ S.points, ∃ k : ℤ, (x.val : ℤ)-y.val = r+b*k := by
  obtain ⟨x,hx,y,hy,he⟩ := S.covers (r : ZMod b)
  have hd : (b : ℤ) ∣ ((x.val:ℤ)-y.val-r) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [he]
  obtain ⟨k,hk⟩ := hd
  exact ⟨x,hx,y,hy,k,by linarith only [hk]⟩

private theorem cheap_mul {b d : ℕ} [NeZero b] [NeZero d] {s t : ℝ}
    (hs : Cheap b s) (ht : Cheap d t) (hs0 : 0 ≤ s) : Cheap (b*d) (s*t) := by
  classical
  obtain ⟨B,hB⟩ := hs
  obtain ⟨D,hD⟩ := ht
  let put (x : ZMod b × ZMod d) : ZMod (b*d) := ((x.1.val : ℕ) : ZMod (b*d)) + b*x.2.val
  let P := (B.points ×ˢ D.points).image put
  refine ⟨⟨P, ?_⟩, ?_⟩
  · intro r
    obtain ⟨x,hx,y,hy,k,hxy⟩ := representative B r.val
    obtain ⟨u,hu,v,hv,l,huv⟩ := representative D (-k)
    refine ⟨_,mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩,
      _,mem_image.mpr ⟨(y,v),mem_product.mpr ⟨hy,hv⟩,rfl⟩,?_⟩
    have he : (x.val:ℤ)+b*u.val-(y.val+b*v.val) = r.val+((b*d:ℕ):ℤ)*l := by
      push_cast
      linear_combination hxy+(b:ℤ)*huv
    have hz : (b : ZMod (b*d))*d = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    simpa [put, hz] using congrArg (Int.cast : ℤ → ZMod (b*d)) he
  · have hcnt : (P.card : ℝ) ≤ (B.points.card:ℝ)*D.points.card := by
      exact_mod_cast (card_image_le.trans_eq (card_product ..) :
        P.card ≤ B.points.card*D.points.card)
    change (P.card:ℝ) ≤ s*t*Real.sqrt ((b*d:ℕ):ℝ)
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    exact hcnt.trans ((mul_le_mul hB hD (by positivity) (by positivity)).trans_eq (by ring))

private theorem cheap_pow {b : ℕ} [NeZero b] {a : ℝ} (ha : 0 ≤ a) (h : Cheap b a) (m : ℕ) :
    Cheap (b^m) (a^m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ⟨⟨{0}, fun x ↦ ⟨0, by simp, 0, by simp, Subsingleton.elim ..⟩⟩, by simp⟩
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact cheap_mul ih h (by positivity)

private theorem prime_cost {j p : ℕ} (hj : 2 ≤ j) (hp : p.Prime) (hjp : j^8 ≤ p) :
    Cheap ((p-1)*p) (1+16/(j:ℝ)^4) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hs⟩ := ruzsa p
  have hjs : j^4 ≤ p.sqrt := Nat.le_sqrt.mpr ((show j^4*j^4 = j^8 by ring).le.trans hjp)
  have h2 : 2 ≤ p.sqrt := (hj.trans (Nat.le_self_pow (by decide) j)).trans hjs
  have hNat : 4*(p.sqrt+2)*j^4 ≤ 16*(p-1) := by
    have hp' := Nat.sub_add_cancel hp.one_le
    nlinarith only [Nat.mul_le_mul (show p.sqrt+2 ≤ 2*p.sqrt by omega) hjs, Nat.sqrt_le p, hp', hp.two_le]
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hcost : (4 : ℝ)*(p.sqrt+2) ≤ (16/(j:ℝ)^4)*((p-1:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hNat
  have hroot : ((p-1:ℕ):ℝ) ≤ Real.sqrt (((p-1)*p:ℕ):ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (by simpa [sq] using Nat.mul_le_mul_left (p-1) (Nat.sub_le p 1))
  refine ⟨S, (show (S.points.card:ℝ) ≤ ((p-1:ℕ):ℝ)+4*(p.sqrt+2) by exact_mod_cast hs).trans ?_⟩
  calc
    _ ≤ (1+16/(j:ℝ)^4)*((p-1:ℕ):ℝ) := by linarith only [hcost]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

private theorem power_denom (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^n*(1-n*u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg u)]

private theorem scales {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (1+1/(j:ℝ))^8 ≤ 2 ∧
      (1+1/(j:ℝ))^16 ≤ (1+ε)*(1-(1/(j:ℝ))^8) ∧
      16*(16+(1/(j:ℝ))^2)*(1/(j:ℝ))^2 ≤ ε/(1+ε) := by
  have hi : Tendsto (fun j : ℕ ↦ 1/(j:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ev {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
      ∀ᶠ j : ℕ in atTop, f (1/j) < g (1/j) :=
    ((hf.tendsto 0).comp hi).eventually_lt ((hg.tendsto 0).comp hi) h
  filter_upwards [ev (f := fun x ↦ (1+x)^8) (g := fun _ ↦ 2) (by fun_prop) (by fun_prop)
    (by norm_num), ev (f := fun x ↦ (1+x)^16) (g := fun x ↦ (1+ε)*(1-x^8))
    (by fun_prop) (by fun_prop) (by simpa),
    ev (f := fun x ↦ 16*(16+x^2)*x^2) (g := fun _ ↦ ε/(1+ε))
    (by fun_prop) (by fun_prop) (by simp; positivity)] with j h₁ h₂ h₃ using ⟨h₁.le,h₂.le,h₃.le⟩

private theorem coarse_factor (B J X : ℕ) (hB : 0 < B)
    (hX : (2*(J^8+2))^2*B ≤ X) :
    ∃ r : ℕ, r.Prime ∧ J^8 ≤ r ∧ ((r-1)*r)*B ≤ X ∧ X ≤ 8*((r-1)*r)*B := by
  let w := X/B
  let a := w.sqrt/2
  have hlarge : 2*(J^8+2) ≤ w.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]; exact (Nat.le_div_iff_mul_le hB).mpr hX)
  have ha : J^8+2 ≤ a := by dsimp only [a]; omega
  obtain ⟨r,hr,har,hra⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hsmall : (r-1)*r ≤ w := by
    have hrw : r ≤ w.sqrt := by dsimp [a] at hra; omega
    exact (Nat.mul_le_mul ((Nat.sub_le ..).trans hrw) hrw).trans (Nat.sqrt_le _)
  have hw : w < (w.sqrt+1)*(w.sqrt+1) := Nat.lt_succ_sqrt _
  have hnear : w.sqrt+1 ≤ 2*r := by dsimp [a] at har; omega
  have hbig : w < 8*((r-1)*r) := by
    have hh := Nat.sub_add_cancel hr.one_le
    nlinarith only [hw.trans_le (Nat.mul_le_mul hnear hnear),
      Nat.mul_le_mul_right r (show r ≤ 2*(r-1) by omega)]
  refine ⟨r,hr,by omega, (Nat.le_div_iff_mul_le hB).mp hsmall,?_⟩
  exact ((Nat.div_lt_iff_lt_mul hB).mp hbig).le

private theorem mix {b d v m X : ℕ} (hb : 0 < b) (h0 : v*b^m ≤ X) (hm : X ≤ v*d^m)
    {ε : ℝ} (hε : 0 < ε) (hmesh : (d:ℝ) ≤ (1+ε)*b) :
    ∃ i ≤ m, let P := v*b^(m-i)*d^i
             P ≤ X ∧ (X:ℝ) ≤ (1+ε)*P := by
  let P (i : ℕ) := v*b^(m-i)*d^i
  let i := Nat.findGreatest (fun j ↦ P j ≤ X) m
  have hi : i ≤ m := Nat.findGreatest_le ..
  have hp : P i ≤ X := Nat.findGreatest_spec (P := fun i ↦ P i ≤ X) (Nat.zero_le m)
    (by simpa [P] using h0)
  refine ⟨i,hi,hp,?_⟩
  change (X:ℝ) ≤ (1+ε)*(P i:ℕ)
  by_cases eq : i=m
  · have hx : X ≤ P i := by simpa [eq,P] using hm
    exact (Nat.cast_le.mpr hx).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hnext : X < P (i+1) := by
    by_contra! h
    have := Nat.le_findGreatest (P := fun j ↦ P j ≤ X) (show i+1 ≤ m by omega) h
    change i+1 ≤ i at this
    omega
  have hid : P (i+1)*b = P i*d := by
    dsimp only [P]
    rw [show m-i = (m-(i+1))+1 by omega, pow_succ b, pow_succ d]
    ring
  have hid' : (P (i+1):ℝ)*b = P i*d := by exact_mod_cast hid
  apply (Nat.cast_le.mpr hnext.le).trans
  apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by exact_mod_cast hb)
  linarith only [hid', mul_le_mul_of_nonneg_left hmesh (Nat.cast_nonneg (α := ℝ) (P i))]

/-- Near-optimal cyclic digit periods approximate every sufficiently large target from below. -/
theorem dense_periods {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ b ≤ X ∧ (X:ℝ) ≤ (1+ε)*b ∧
      ∃ S : CyclicBasis b, (S.points.card:ℝ) ≤ (1+ε)*Real.sqrt b := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (scales hε)
  obtain ⟨j,hj,p,q,hp,hq,hlo,hgap,hhi⟩ := separated_primes (max L 2)
  have hj₂ : 2 ≤ j := (le_max_right ..).trans hj
  obtain ⟨hup,hmesh,hsmall⟩ := hL j ((le_max_left ..).trans hj)
  have jpos : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hpq : p ≤ q := by omega
  let b := (p-1)*p
  let d := (q-1)*q
  let m := 16*j^2
  let u := 16/(j:ℝ)^4
  have bp : 0 < b := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hp.pos
  have dp : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) hq.pos
  have : NeZero b := ⟨bp.ne'⟩
  have : NeZero d := ⟨dp.ne'⟩
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have bR : (b:ℝ) = ((p:ℝ)-1)*p := by simp [b,Nat.cast_sub hp.one_le]
  have dR : (d:ℝ) = ((q:ℝ)-1)*q := by simp [d,Nat.cast_sub hq.one_le]
  have jp : (j:ℝ)^8 ≤ p := by exact_mod_cast hlo
  have jmin : (1:ℝ) ≤ (j:ℝ)^8 := by exact_mod_cast (Nat.one_le_pow _ _ (by omega : 0 < j))
  have pq : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have qu : (q:ℝ) ≤ ((j:ℝ)+1)^8 := by exact_mod_cast hhi.le
  have jscale : (1+1/(j:ℝ))*j = j+1 := by field_simp
  have pu : (p:ℝ) ≤ 2*(j:ℝ)^8 := by
    apply (pq.trans qu).trans
    rw [← jscale, mul_pow]
    exact mul_le_mul_of_nonneg_right hup (by positivity)
  have mesh : (d:ℝ) ≤ (1+ε)*b := by
    rw [bR, dR]
    calc
      _ ≤ (q:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      _ ≤ (((j:ℝ)+1)^8)^2 := pow_le_pow_left₀ (by positivity) qu _
      _ = (1+1/(j:ℝ))^16*j^16 := by rw [← mul_pow,jscale]; ring
      _ ≤ (1+ε)*(1-(1/(j:ℝ))^8)*j^16 := mul_le_mul_of_nonneg_right hmesh (by positivity)
      _ = (1+ε)*(((j:ℝ)^8-1)*j^8) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (sub_le_sub_right jp _) jp (by positivity)
        (by linarith only [jmin,jp])) (by positivity)
  have rise : (1+1/(2*(j:ℝ)^2))*b ≤ d := by
    have hx : (p:ℝ)/(2*j^2) ≤ (j:ℝ)^6 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [pu])
    have gapR : (p:ℝ)+(j:ℝ)^6 ≤ q := by exact_mod_cast hgap
    have hmul : (1+1/(2*(j:ℝ)^2))*p ≤ q := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith only [hx,gapR]
    rw [bR,dR,← mul_assoc, mul_comm _ ((p:ℝ)-1), mul_assoc]
    exact mul_le_mul (sub_le_sub_right pq _) hmul (by positivity) (by linarith only [pq,jp,jmin])
  have eight : 8*b^m ≤ d^m := by
    have hpow := pow_le_pow_left₀ (by positivity) rise m
    rw [mul_pow] at hpow
    have hBern := one_add_mul_le_pow ((by norm_num : (-2:ℝ) ≤ 0).trans
      (by positivity : (0:ℝ) ≤ 1/(2*j^2))) m
    have he : (m:ℝ)*(1/(2*(j:ℝ)^2)) = 8 := by dsimp [m]; push_cast; field_simp; norm_num
    rw [he] at hBern
    exact_mod_cast (mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ (1+1/(2*j^2))^m by linarith)
      (show 0 ≤ (b:ℝ)^m by positivity)).trans hpow
  have budget : (1+u)^(m+1) ≤ 1+ε := by
    have hs : ((m:ℝ)+1)*u ≤ ε/(1+ε) := by
      apply le_trans _ hsmall
      dsimp [m,u]; push_cast
      apply le_of_eq
      field_simp
    have hs' := (le_div_iff₀ (show 0 < 1+ε by positivity)).mp hs
    have ht : 1 ≤ (1-((m:ℝ)+1)*u)*(1+ε) := by linarith only [hs']
    have hh := power_denom (m+1) u0
    rw [Nat.cast_add, Nat.cast_one] at hh
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (1+u)^(m+1) by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+ε by positivity)]
  have hbasis := prime_cost hj₂ hp hlo
  have dbasis := prime_cost hj₂ hq (hlo.trans hpq)
  filter_upwards [eventually_ge_atTop ((2*(j^8+2))^2*b^m)] with X hX
  obtain ⟨r,hr,hjr,hv,hw⟩ := coarse_factor (b^m) j X (pow_pos bp _) hX
  let v := (r-1)*r
  have vp : 0 < v := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) hr.pos
  have : NeZero v := ⟨vp.ne'⟩
  have hmax : X ≤ v*d^m := hw.trans (by
    simpa [v,mul_assoc,mul_left_comm,mul_comm] using (Nat.mul_le_mul_left v eight))
  obtain ⟨i,hi,hlo',hhi'⟩ := mix bp hv hmax hε mesh
  have cu : Cheap (v*b^(m-i)*d^i) ((1+u)*(1+u)^(m-i)*(1+u)^i) :=
    cheap_mul (cheap_mul (prime_cost hj₂ hr hjr) (cheap_pow (by positivity) hbasis _) (by positivity))
      (cheap_pow (by positivity) dbasis _) (by positivity)
  obtain ⟨S,hS⟩ := cu
  refine ⟨_, Nat.mul_pos (Nat.mul_pos vp (pow_pos bp _)) (pow_pos dp _), hlo', hhi', S, hS.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hi, ← pow_succ']

/-- Ordinary representatives of a digit difference, including the zero carry at residue zero. -/
theorem digit_witness {b : ℕ} [NeZero b] (S : CyclicBasis b) {r : ℕ} (hr : r < b) :
    ∃ c : ℕ, c ≤ 1 ∧ (r = 0 → c = 0) ∧ ∃ x ∈ S.points, ∃ y ∈ S.points,
      (x.val:ℤ)-y.val = r-b*c := by
  obtain ⟨x,hx,y,hy,k,hk⟩ := representative S r
  have hxb : (x.val:ℤ) < b := by exact_mod_cast x.val_lt
  have hyb : (y.val:ℤ) < b := by exact_mod_cast y.val_lt
  have hr' : (r:ℤ) < b := by exact_mod_cast hr
  have hk₁ : k ≤ 0 := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega) (Int.natCast_nonneg b)
    omega
  have hk₂ : -1 ≤ k := by
    by_contra! hh
    have h := mul_le_mul_of_nonneg_left (show k ≤ (-2:ℤ) by omega) (Int.natCast_nonneg b)
    omega
  interval_cases k
  · refine ⟨1, le_rfl, ?_, x,hx,y,hy,?_⟩
    · rintro rfl
      simp only [Nat.cast_zero, zero_add, mul_neg, mul_one] at hk
      omega
    · simpa only [Nat.cast_one, mul_one, mul_neg, sub_eq_add_neg] using hk
  · exact ⟨0, by decide, fun _ ↦ rfl, x,hx,y,hy, by simpa using hk⟩

end SparseRulers.CyclicBasis

#print axioms SparseRulers.CyclicBasis.dense_periods
