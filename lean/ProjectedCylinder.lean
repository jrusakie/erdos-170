module

public import VertexSpaces
public import ProjectionCount
public import SparseRulers.Cylinder
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # One projected cylinder from all the matchings -/

namespace SparseRulers.Projection

open Finset Module
open scoped BigOperators Classical

section Average

variable {K W V : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] [Fintype V] [Fintype (V →ₗ[K] K)]

/-- Charge only labels in the annihilator of a failed edge. If the edge line itself
collapses, this set can be the whole dual. -/
noncomputable def lost (T : W →ₗ[K] V) (U : Subspace K W) (w : W) :
    Finset (Dual K V) :=
  if Set.InjOn T (U : Set W) then ∅ else univ.filter fun f ↦ f (T w) = 0

private theorem mean_lost [Fintype (W →ₗ[K] V)] (U : Subspace K W) [Fintype U]
    (hcard : Fintype.card U = Fintype.card V) {w : W} (hw : w ≠ 0) :
    (𝔼 T : W →ₗ[K] V, ((lost T U w).card : ℝ)) ≤ Fintype.card (Dual K V) *
      (1 / (Fintype.card K * ((Fintype.card K : ℝ) - 1)) + 1 / Fintype.card V) := by
  let g : ℝ := Fintype.card (Dual K V)
  let q : ℝ := Fintype.card K
  let fail (T : W →ₗ[K] V) : ℝ := if Set.InjOn T (U : Set W) then 0 else 1
  let kill (T : W →ₗ[K] V) : ℝ := if T w = 0 then 1 else 0
  have hg : 0 < g := by dsimp [g]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have point (T : W →ₗ[K] V) : ((lost T U w).card : ℝ) ≤ g * (fail T / q + kill T) := by
    by_cases hi : Set.InjOn T (U : Set W)
    · simp only [lost, if_pos hi, card_empty, Nat.cast_zero, fail, zero_div, zero_add]
      dsimp [kill]
      split <;> positivity
    by_cases hz : T w = 0
    · simp only [lost, fail, kill, if_neg hi, if_pos hz, hz, map_zero, filter_true,
        card_univ]
      change g ≤ g * (1 / q + 1)
      exact le_mul_of_one_le_right hg.le (by linarith only [one_div_pos.mpr hq])
    have h := mean_killed (K := K) (V := K) hz
    rw [Fintype.expect_eq_sum_div_card, sum_boole] at h
    have hh := (div_eq_iff hg.ne').mp h
    simpa [lost, fail, kill, hi, hz, g, q, mul_comm] using hh.le
  have he := expect_le_expect (s := univ) (fun T _ ↦ point T)
  rw [← mul_expect, expect_add_distrib, ← expect_div] at he
  have hf : (𝔼 T, fail T) ≤ 1 / (q - 1) := mean_irregular U hcard
  have hk : (𝔼 T, kill T) = 1 / Fintype.card V := mean_killed hw
  rw [hk] at he
  apply he.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hg.le)
  calc
    _ ≤ (1 / (q - 1)) / q := by gcongr
    _ = _ := by dsimp [q]; rw [div_div, mul_comm]

end Average

set_option maxHeartbeats 800000 in
/-- Each index in a row labels the two distinct ends of one edge. The embedding requires
all endpoints in that row to be distinct. A mark can participate again in any other row. -/
theorem project_matchings {n q : ℕ} [Fact q.Prime] (hn : 0 < n) (B J : Finset ℕ)
    (hB : B ⊆ range n) (hJ : J ⊆ range n)
    (edges : (d : J) → Bool × Option (ZMod q) ↪ B)
    (lengths : ∀ d i, (edges d (true, i)).val = (edges d (false, i)).val + d.val) :
    ∃ t, ∃ C : Cylinder (Fin t → ZMod q), C.length = n ∧
      C.mass ≤ B.card / Real.sqrt ((n : ℝ)*q) ∧
      C.loss ≤ 1 - J.card / (n : ℝ) + (q+1) / ((q : ℝ)*(q-1)) + (q+1) / (q : ℝ)^3 := by
  classical
  let K := ZMod q
  let h := J.card + 1
  let t := 2*h+1
  let W := Ambient K B J
  let V := Fin t → K
  let G := Dual K V
  letI : Fintype W := by dsimp [W, Ambient, RowBlock, K]; infer_instance
  letI : Fintype G := Fintype.ofInjective (fun f : G ↦ (f : V → K)) DFunLike.coe_injective
  letI : Fintype (W →ₗ[K] V) :=
    Fintype.ofInjective (fun f : W →ₗ[K] V ↦ (f : W → V)) DFunLike.coe_injective
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have qR : 1 < (q : ℝ) := by exact_mod_cast hq
  have nR : 0 < (n : ℝ) := by exact_mod_cast hn
  have cardK : Fintype.card K = q := ZMod.card _
  have dimV : finrank K V = t := by simp [V]
  have cardV : Fintype.card V = q^t := by rw [Module.card_eq_pow_finrank (K := K), dimV, cardK]
  let repr : G ≃ₗ[K] V := (Module.finBasis K V).toDualEquiv.symm
  have cardG : Fintype.card G = q^t := (Fintype.card_congr repr.toEquiv).trans cardV
  let U := vertexSpace edges
  let sumU (d : J) (i : Option K) := U (edges d (false,i)) ⊔ U (edges d (true,i))
  let w (d : J) (i : Option K) : W := edgeVector d i
  have infU d i : U (edges d (false,i)) ⊓ U (edges d (true,i)) = K ∙ w d i :=
    vertex_inf edges lengths d i
  have dimU b : finrank K (U b) = h+1 := by
    simpa only [Fintype.card_coe] using vertexSpace_dim edges b
  have dimS d i : finrank K (sumU d i) = t := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (U (edges d (false,i))) (U (edges d (true,i)))
    rw [infU, finrank_span_singleton (show w d i ≠ 0 from edgeVector_ne d i), dimU, dimU] at he
    change finrank K (sumU d i) + 1 = (h+1)+(h+1) at he
    change finrank K (sumU d i) = 2*h+1
    omega
  let holes (T : W →ₗ[K] V) (d : J) (i : Option K) := lost T (sumU d i) (w d i)
  let r : ℝ := 1 / ((q : ℝ)*(q-1)) + 1 / (q : ℝ)^t
  have rowmean d i : (𝔼 T, ((holes T d i).card : ℝ)) ≤ Fintype.card G * r := by
    have hc : Fintype.card (sumU d i) = Fintype.card V := by
      rw [Module.card_eq_pow_finrank (K := K), dimS, cardK, cardV]
    simpa only [ZMod.card, cardV, Nat.cast_pow] using mean_lost (sumU d i) hc (edgeVector_ne d i)
  let total (T : W →ₗ[K] V) : ℝ := ∑ d, ∑ i, (holes T d i).card
  obtain ⟨T, _, hmin⟩ := univ.exists_min_image total univ_nonempty
  have hav : total T ≤ 𝔼 T', total T' := le_expect univ_nonempty hmin
  simp only [total, expect_sum_comm] at hav
  have hsum := hav.trans (sum_le_sum fun d _ ↦ sum_le_sum fun i _ ↦ rowmean d i)
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_coe,
    Nat.cast_add, Nat.cast_one, cardK] at hsum
  let fibre (b : B) : Subspace K G := ((U b).map T).dualAnnihilator
  let labels (b : B) : Finset G :=
    if Set.InjOn T ((U b) : Set W) then (fibre b : Set G).toFinset else ∅
  let marks := univ.biUnion fun b : B ↦ ({((b.val : ℕ) : ℤ)} ×ˢ labels b)
  let bad := ((range n \ J) ×ˢ (univ : Finset G)) ∪ univ.biUnion (fun d : J ↦
    {d.val} ×ˢ univ.biUnion (holes T d))
  have hmark {b : B} (hb : Set.InjOn T ((U b) : Set W)) {f : G} (hf : f ∈ fibre b) :
      ((b.val : ℤ), f) ∈ marks := by
    exact mem_biUnion.mpr ⟨b, mem_univ _, by simp [labels, hb, hf]⟩
  let C : Cylinder G := {
    length := n, pos := hn, marks := marks, exceptions := bad
    bounds := by
      intro x hx
      obtain ⟨b, _, hb⟩ := mem_biUnion.mp hx
      have he := mem_singleton.mp (mem_product.mp hb).1
      exact he ▸ ⟨by positivity, by exact_mod_cast mem_range.mp (hB b.property)⟩
    covers := by
      intro j hj g hg
      have hjJ : j ∈ J := by
        by_contra he
        exact hg (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr hj, he⟩, mem_univ _⟩))
      let d : J := ⟨j, hjJ⟩
      obtain ⟨i, hi⟩ := kills_edge (B := B) (g.comp T) d
      change g (T (w d i)) = 0 at hi
      have reg : Set.InjOn T ((sumU d i) : Set W) := by
        by_contra h
        apply hg
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨d, mem_univ _, mem_product.mpr ⟨mem_singleton_self _, mem_biUnion.mpr ?_⟩⟩
        exact ⟨i, mem_univ _, by simp [holes, lost, h, hi]⟩
      have hg' : g ∈ fibre (edges d (false,i)) ⊔ fibre (edges d (true,i)) := by
        dsimp only [fibre]
        rw [edge_fibers T _ _ reg, infU, Submodule.map_span, Set.image_singleton]
        apply (Submodule.mem_dualAnnihilator g).mpr
        exact fun x hx ↦ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (show T (w d i) ∈ LinearMap.ker g from hi))) hx
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hg'
      refine ⟨_, hmark (reg.mono (fun _ hx ↦ (le_sup_right : U _ ≤ sumU d i) hx)) hy,
        _, hmark (reg.mono (fun _ hx ↦ (le_sup_left : U _ ≤ sumU d i) hx))
        ((fibre _).neg_mem hx), Prod.ext ?_ ?_⟩
      · change ((edges d (true,i)).val : ℤ) - (edges d (false,i)).val = d.val
        rw [lengths, Nat.cast_add]; abel
      · change y - -x = g
        simpa [add_comm] using hxy }
  refine ⟨t, C.relabel repr.toAddEquiv, rfl, ?_, ?_⟩
  · rw [Cylinder.relabel_mass]
    have hlabels (b : B) : (labels b).card ≤ q^h := by
      by_cases inj : Set.InjOn T ((U b) : Set W)
      · have hr := (LinearEquiv.ofInjective (T.domRestrict (U b)) (fun a b he ↦
            Subtype.ext (inj a.property b.property he))).finrank_eq
        rw [LinearMap.range_domRestrict, dimU] at hr
        have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq ((U b).map T)
        rw [← hr, dimV] at hd
        change h+1 + finrank K (fibre b) = 2*h+1 at hd
        have hf : finrank K (fibre b) = h := by omega
        simp only [labels, if_pos inj, Set.toFinset_card]
        change Fintype.card ↥(fibre b) ≤ q^h
        rw [Module.card_eq_pow_finrank (K := K), hf, cardK]
      · simp [labels, inj]
    have hc : marks.card ≤ B.card*q^h := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := univ) (fun (b : B) _ ↦ hlabels b)
    have hv : (n : ℝ)*Fintype.card G = ((n : ℝ)*q) * ((q : ℝ)^h)^2 := by
      rw [cardG, Nat.cast_pow]
      simp [t, pow_succ, pow_mul, mul_comm, mul_assoc]
    change marks.card / Real.sqrt ((n : ℝ)*Fintype.card G) ≤ _
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh : (marks.card : ℝ) ≤ B.card*(q : ℝ)^h := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg ((n : ℝ)*q))]
  · rw [Cylinder.relabel_loss]
    have hb : bad.card ≤ (n-J.card)*Fintype.card G + ∑ d : J, ∑ i, (holes T d i).card := by
      apply (card_union_le ..).trans (Nat.add_le_add ?_ (card_biUnion_le.trans ?_))
      · simp [card_sdiff_of_subset hJ]
      · simpa using sum_le_sum (s := univ) fun d _ ↦ card_biUnion_le (s := univ) (t := holes T d)
    have hJn : J.card ≤ n := (card_le_card hJ).trans_eq (card_range _)
    have hb' : (bad.card : ℝ) ≤ (n-J.card : ℝ)*Fintype.card G + ∑ d : J, ∑ i, ((holes T d i).card : ℝ) := by
      have hh := (Nat.cast_le (α := ℝ)).mpr hb
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hJn] using hh
    have ht : (q : ℝ)^3 ≤ (q : ℝ)^t := pow_le_pow_right₀ qR.le (by dsimp [t,h]; omega)
    have hr : 0 ≤ r := by have := sub_pos.mpr qR; dsimp [r]; positivity
    have hJr : (J.card : ℝ) ≤ n := by exact_mod_cast hJn
    have he : (bad.card : ℝ) ≤ (n-J.card : ℝ)*Fintype.card G +
        (n : ℝ)*((q+1)*(Fintype.card G * r)) := by
      apply hb'.trans (add_le_add_right (hsum.trans ?_) _)
      gcongr
    change (bad.card : ℝ) / ((n : ℝ)*Fintype.card G) ≤ _
    have hg : (0 : ℝ) < Fintype.card G := by positivity
    have hnrm : (bad.card : ℝ) / ((n : ℝ)*Fintype.card G) ≤ 1 - J.card/n + (q+1)*r := by
      apply (div_le_iff₀ (mul_pos nR hg)).mpr (he.trans_eq ?_)
      field_simp
    apply hnrm.trans
    dsimp only [r]
    have := one_div_le_one_div_of_le (by positivity : 0 < (q : ℝ)^3) ht
    nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (q : ℝ)+1),
      show ((q:ℝ)+1) / (q*(q-1)) = (q+1)*(1 / (q*(q-1))) by ring,
      show ((q:ℝ)+1) / q^3 = (q+1)*(1 / q^3) by ring]

end SparseRulers.Projection

#print axioms SparseRulers.Projection.project_matchings
