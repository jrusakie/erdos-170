module

public import SparseRulers.CarryDigits
public import SparseRulers.Cylinder

@[expose] public section

/-! # Filling the exceptional distances inside an ordinary interval -/

namespace SparseRulers.Cylinder

open Finset

private theorem repair_counts (C : Cylinder (ZMod 1)) {v : ℕ} (P : CarryDigits v)
    (hv : C.length < v) :
    ∃ A : Finset ℕ, IsRuler (C.length*v-1) A ∧ ∃ s : ℕ,
      A.card ≤ C.marks.card*P.points.card + 3*s ∧ s^2 ≤ 4*(2*C.exceptions.card+1)*v := by
  classical
  let L := C.length
  have hL : 0 < L := C.pos
  have hv0 : 0 < v := hL.trans hv
  let base := C.marks.image (fun z ↦ z.1.toNat)
  have base_lt {x} (hx : x ∈ base) : x < L := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := C.bounds z hz
    dsimp [L]
    omega
  have base_covers (d : ℕ) (hd : d<L) (he : (d,0) ∉ C.exceptions) : Measures base d := by
    obtain ⟨x,hx,y,hy,hxy⟩ := C.covers d hd 0 he
    refine ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,_,mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    change (↑x.1.toNat : ℤ)-↑y.1.toNat = d
    rw [Int.toNat_of_nonneg (C.bounds x hx).1,Int.toNat_of_nonneg (C.bounds y hy).1]
    exact congrArg (fun z : ℤ × ZMod 1 ↦ z.1) hxy
  let bad := (range L).filter fun t ↦
    t = L-1 ∨ (t,0) ∈ C.exceptions ∨ (t+1,0) ∈ C.exceptions
  let J := bad.card
  have hJ : J ≤ 2*C.exceptions.card+1 := by
    let lo := C.exceptions.image Prod.fst
    let hi := C.exceptions.image (fun z ↦ z.1-1)
    have sub : bad ⊆ (lo ∪ hi) ∪ {L-1} := by
      intro t ht
      rcases (mem_filter.mp ht).2 with rfl | h | h
      · simp
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,h,by simp⟩))
    have h1 : lo.card ≤ C.exceptions.card := card_image_le
    have h2 : hi.card ≤ C.exceptions.card := card_image_le
    have hb := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
    rw [card_singleton] at hb
    change bad.card ≤ _
    omega
  have hJL : J ≤ L := (card_filter_le ..).trans_eq (card_range L)
  have hJ0 : 0 < J := card_pos.mpr ⟨L-1,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
  let s := (J*v).sqrt+1
  have hs : 0 < s := Nat.succ_pos _
  have hvS : s ≤ v := by
    have hh : J*v < v*v := Nat.mul_lt_mul_of_pos_right (hJL.trans_lt hv) hv0
    have := Nat.sqrt_lt.mpr hh
    dsimp [s]; omega
  have hroot := Nat.sqrt_le (J*v)
  have hJv : J ≤ s := by
    have hle : J*J ≤ J*v := Nat.mul_le_mul_left J (hJL.trans hv.le)
    have := Nat.le_sqrt.mpr hle
    dsimp [s]; omega
  have hgrid : J*(v/s) ≤ s := by
    have h1 := Nat.lt_succ_sqrt (J*v)
    have h2 := Nat.mul_le_mul_left J (Nat.div_mul_le_self v s)
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h hs
    dsimp only [s] at h3 h2
    nlinarith only [h1,h2,h3]
  let body := (base ×ˢ P.points).image fun z ↦ z.1*v+z.2
  let anchors := (bad ×ˢ range (v/s+1)).image fun z ↦ z.1*v+(v-1-z.2*s)
  let A := (body ∪ range s) ∪ anchors
  have hbody {x u} (hx : x ∈ base) (hu : u ∈ P.points) : x*v+u ∈ A :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩))
  have inside_band {t r : ℕ} (ht : t<L) (hr : r<v) : t*v+r ≤ L*v-1 := by
    have := Nat.mul_le_mul_right v (show t+1 ≤ L from ht)
    rw [Nat.add_mul,one_mul] at this
    omega
  refine ⟨A, ⟨?_,?_⟩, s,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with hb | hh
    · rcases mem_union.mp hb with hb | h
      · obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hb
        exact inside_band (base_lt (mem_product.mp hx).1) (P.bounded _ (mem_product.mp hx).2)
      · have := mem_range.mp h
        have := inside_band (t := 0) hL (r := a) (by omega)
        simpa [L] using this
    · obtain ⟨⟨t,i⟩,ht,rfl⟩ := mem_image.mp hh
      have ht' := mem_range.mp (mem_filter.mp (mem_product.mp ht).1).1
      exact inside_band ht' (by change v-1-i*s < v; omega)
  · intro d _ hd
    let t := d/v
    let r := d%v
    have hr : r < v := Nat.mod_lt _ hv0
    have ht : t < L := (Nat.div_lt_iff_lt_mul hv0).mpr (by
      have := Nat.mul_pos hL hv0
      change d ≤ L*v-1 at hd
      omega)
    have hde : t*v+r=d := by dsimp [t,r]; rw [Nat.mul_comm, Nat.div_add_mod]
    by_cases hbad : t ∈ bad
    · let z := v-1-r
      let i := z/s
      let w := z%s
      have hi : i ≤ v/s := Nat.div_le_div_right (by dsimp [z]; omega)
      have hw : w < s := Nat.mod_lt _ hs
      have he : i*s+w=z := by dsimp [i,w]; rw [Nat.mul_comm,Nat.div_add_mod]
      have hanchor : t*v+(v-1-i*s) ∈ A := mem_union_right _ (mem_image.mpr
        ⟨(t,i),mem_product.mpr ⟨hbad,mem_range.mpr (by omega)⟩,rfl⟩)
      refine ⟨w,mem_union_left _ (mem_union_right _ (mem_range.mpr hw)),?_⟩
      have eq : w+d = t*v+(v-1-i*s) := by dsimp only [z] at he; omega
      rwa [eq]
    · have hn := fun h ↦ hbad (mem_filter.mpr ⟨mem_range.mpr ht,h⟩)
      change ¬(t=L-1 ∨ (t,0) ∈ C.exceptions ∨ (t+1,0) ∈ C.exceptions) at hn
      obtain ⟨c,hc,x,hx,y,hy,he⟩ := P.total r hr 0 (by decide)
      have htc : t+c<L := by have hnot : t ≠ L-1 := fun he ↦ hn (Or.inl he); omega
      have hexc : (t+c,0) ∉ C.exceptions := by
        interval_cases c <;> simp_all
      obtain ⟨X,hX,Y,hY,hXY⟩ := base_covers (t+c) htc hexc
      refine ⟨Y*v+y,hbody hY hy,?_⟩
      have hsum : Y*v+y+d=X*v+x := by
        have hZ : (Y : ℤ)*v+y+d = X*v+x := by
          rw [← hde]
          push_cast at *
          linear_combination -(v : ℤ)*hXY-he
        exact_mod_cast hZ
      rw [hsum]
      exact hbody hX hx
  · have hb : body.card ≤ C.marks.card*P.points.card :=
      card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul_right _ card_image_le))
    have ha : anchors.card ≤ J*(v/s+1) := card_image_le.trans_eq (by simp [J])
    have bound := (card_union_le (body ∪ range s) anchors).trans
      (Nat.add_le_add ((card_union_le body (range s)).trans (Nat.add_le_add_right hb _)) ha)
    rw [card_range, Nat.mul_add, mul_one] at bound
    change ((body ∪ range s) ∪ anchors).card ≤ _
    omega
  · have hrpos : 1 ≤ (J*v).sqrt := Nat.le_sqrt.mpr (by have := Nat.mul_pos hJ0 hv0; omega)
    change ((J*v).sqrt+1)^2 ≤ _
    nlinarith only [Nat.mul_self_le_mul_self (show (J*v).sqrt+1 ≤ 2*(J*v).sqrt by omega),
      hroot, Nat.mul_le_mul_right v hJ]

/-- Quantitative repair of an arbitrary scalar cylinder. The normalization uses the
number of sites. The period can be chosen beyond any prescribed threshold. -/
theorem repair_bound (C : Cylinder (ZMod 1)) {γ : ℝ} (hγ : 0 < γ) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, IsRuler N A ∧ (A.card : ℝ) ≤
      ((1 + γ) * C.mass + 6 * Real.sqrt (2 * C.loss + 1 / C.length)) * Real.sqrt (N + 1) := by
  obtain ⟨v, hvmin, hv, P, hp, _⟩ := CarryDigits.arbitrarily_large γ hγ (max (L+2) (C.length+1))
  have hvL : L+2 ≤ v := (le_max_left ..).trans hvmin
  have hvC : C.length < v := (le_max_right ..).trans hvmin
  obtain ⟨A, hA, s, hcard, hs⟩ := repair_counts C P hvC
  have hn := C.pos
  have hn' : (0 : ℝ) < C.length := by exact_mod_cast hn
  have hnv : v ≤ C.length*v := by simpa using Nat.mul_le_mul_right v hn
  refine ⟨C.length*v-1, by omega, A, hA, ?_⟩
  have hsites : ((C.length*v-1 : ℕ) : ℝ) + 1 = C.length * (v : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, sub_add_cancel]
  rw [hsites]
  have seed : C.mass * Real.sqrt C.length = C.marks.card := by
    simp [mass, Real.sqrt_ne_zero'.mpr hn']
  have holes : (2 * C.loss + 1 / C.length) * C.length = 2 * C.exceptions.card + 1 := by
    simp only [loss, ZMod.card, Nat.cast_one, mul_one]
    field_simp
  have he : 0 ≤ C.loss := by unfold loss; positivity
  have hrepair : (3 : ℝ) * s ≤
      (6 * Real.sqrt (2 * C.loss + 1 / C.length)) * Real.sqrt (C.length * (v : ℝ)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * C.loss + 1 / C.length by positivity),
      Real.sq_sqrt (show 0 ≤ C.length * (v : ℝ) by positivity)]
    have hs' : (s : ℝ)^2 ≤ 4*(2*(C.exceptions.card : ℝ)+1)*v := by exact_mod_cast hs
    nlinarith only [hs', congrArg (· * (v : ℝ)) holes]
  have hbody := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) C.marks.card)
  have hcard' : (A.card : ℝ) ≤ C.marks.card * (P.points.card : ℝ) + 3*s := by exact_mod_cast hcard
  rw [add_mul]
  apply hcard'.trans (add_le_add (hbody.trans_eq ?_) hrepair)
  rw [Real.sqrt_mul hn'.le, ← seed]
  ring

/-- A strict squared-cost margin absorbs the conversion from sites to span. -/
theorem rulers_of_repair_margin (C : Cylinder (ZMod 1)) {γ c : ℝ} (hγ : 0 < γ)
    (hc : ((1 + γ) * C.mass + 6 * Real.sqrt (2 * C.loss + 1 / C.length))^2 < c) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, IsRuler N A ∧ (A.card : ℝ)^2 ≤ c * N := by
  let k := (1 + γ) * C.mass + 6 * Real.sqrt (2 * C.loss + 1 / C.length)
  have hk : 0 ≤ k := by dsimp [k, mass]; positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (k^2 / (c-k^2))
  obtain ⟨N, hN, A, hA, hcard⟩ := repair_bound C hγ (max L T)
  refine ⟨N, (le_max_left ..).trans_lt hN, A, hA, ?_⟩
  have hTN : T < N := (le_max_right ..).trans_lt hN
  have hnorm := (div_lt_iff₀ (show 0 < c-k^2 from sub_pos.mpr hc)).mp
    (hT.trans (show (T : ℝ) < N by exact_mod_cast hTN))
  have hsq := (sq_le_sq₀ (by positivity) (mul_nonneg hk (Real.sqrt_nonneg _))).mpr hcard
  change (A.card : ℝ)^2 ≤ (k * Real.sqrt (N+1))^2 at hsq
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  linarith only [hsq, hnorm]

/-- A sufficiently complete scalar seed with the indicated margin gives complete rulers beyond
every prescribed length. The bound includes the loss of one unit from length to span. -/
theorem ordinary_rulers (C : Cylinder (ZMod 1)) (hL : 10^30 ≤ C.length)
    (hm : C.mass ≤ 172961/100000) (he : C.loss ≤ 1/10^18) : HasSquaredCost (374/125) := by
  have hlen : (10 : ℝ)^30 ≤ C.length := by exact_mod_cast hL
  have hi : 1 / (C.length : ℝ) ≤ 1 / 10^30 := one_div_le_one_div_of_le (by norm_num) hlen
  have hroot : Real.sqrt (2*C.loss + 1/C.length) ≤ 1/10^8 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith only [he, hi]⟩
  have hk : (1 + 1/10^6)*C.mass + 6*Real.sqrt (2*C.loss + 1/C.length) ≤ 17297/10000 := by
    linarith only [hm, hroot]
  have h0 : 0 ≤ (1 + 1/10^6)*C.mass + 6*Real.sqrt (2*C.loss + 1/C.length) := by
    unfold mass; positivity
  have hc := (sq_le_sq₀ h0 (by norm_num)).mpr hk
  intro L
  obtain ⟨N, hN, A, hA, ha⟩ := rulers_of_repair_margin C (by norm_num : (0:ℝ) < 1/10^6)
    (lt_of_le_of_lt hc (by norm_num : (17297/10000 : ℝ)^2 < 374/125)) L
  refine ⟨N, hN, A, hA, ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact ha
end SparseRulers.Cylinder
