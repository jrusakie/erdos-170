module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! # Cyclic difference bases of asymptotically optimal size -/

namespace SparseRulers

structure CyclicBasis (b : ℕ) where
  points : Finset (ZMod b)
  covers : ∀ r, ∃ x ∈ points, ∃ y ∈ points, x-y = r

namespace CyclicBasis

open Finset

def grid (h s : ℕ) : Finset (ZMod h) :=
  (range (s+1)).image (fun i : ℕ ↦ (i : ZMod h)) ∪
  (range (s+1)).image (fun i : ℕ ↦ ((i*s : ℕ) : ZMod h))

private theorem grid_card (h s : ℕ) : (grid h s).card ≤ 2*(s+1) := by
  apply (card_union_le _ _).trans
  simpa [two_mul] using Nat.add_le_add
    (card_image_le (s := range (s+1)) (f := fun i : ℕ ↦ (i : ZMod h)))
    (card_image_le (s := range (s+1)) (f := fun i : ℕ ↦ ((i*s : ℕ) : ZMod h)))

private theorem grid_covers (h s : ℕ) [NeZero h] (hs : 0 < s) (hh : h ≤ s*s) (r : ZMod h) :
    ∃ x ∈ grid h s, ∃ y ∈ grid h s, x-y = r := by
  let i := r.val/s+1
  let j := s-r.val%s
  have hi : i ≤ s := by
    have := (Nat.div_lt_iff_lt_mul hs).mpr (r.val_lt.trans_le hh)
    dsimp [i]; omega
  have hj : j ≤ s := Nat.sub_le ..
  refine ⟨((i*s : ℕ) : ZMod h), mem_union_right _ (mem_image.mpr
    ⟨i,mem_range.mpr (by omega),rfl⟩), j, mem_union_left _ (mem_image.mpr
    ⟨j,mem_range.mpr (by omega),rfl⟩), ?_⟩
  have he : i*s = r.val+j := by
    dsimp [i,j]
    rw [Nat.add_mul, Nat.mul_comm (r.val/s)]
    have := Nat.mod_add_div r.val s
    have := Nat.mod_lt r.val hs
    omega
  rw [he, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel_right]

noncomputable def exponent (p : ℕ) [Fact p.Prime] :
    ZMod (p-1) ≃+ Additive (ZMod p)ˣ := by
  have hc : Nat.card (Additive (ZMod p)ˣ) = p-1 := by
    change Nat.card (ZMod p)ˣ = p-1
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  exact (ZMod.ringEquivCongr hc.symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.mpr inferInstance))

/-- The cyclic basis at a specified prime, with an explicit cost for both axes. -/
theorem ruzsa (p : ℕ) [hp : Fact p.Prime] :
    ∃ S : CyclicBasis ((p-1)*p), S.points.card ≤ p-1 + 4*(p.sqrt+2) := by
  classical
  have hp' := hp.out.one_lt
  haveI : NeZero (p-1) := ⟨by omega⟩
  let e := exponent p
  let φ (i : ZMod (p-1)) : ZMod p := (e i).toMul.val
  let graph := univ.image fun i ↦ (i,φ i)
  let s := p.sqrt+1
  let gx := (grid (p-1) s).image (fun i ↦ (i,(0 : ZMod p)))
  let gy := (grid p s).image (fun i ↦ ((0 : ZMod (p-1)),i))
  let S := (graph ∪ gx) ∪ gy
  have hs : 0 < s := Nat.succ_pos _
  have hs' : p ≤ s*s := (Nat.lt_succ_sqrt p).le
  have inc (i : ZMod (p-1)) : (i,φ i) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have covers (a : ZMod (p-1)) (b : ZMod p) : ∃ x ∈ S, ∃ y ∈ S, x-y = (a,b) := by
    by_cases ha : a=0
    · subst a
      obtain ⟨x,hx,y,hy,he⟩ := grid_covers p s hs hs' b
      exact ⟨_,mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩),_,
        mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩), Prod.ext (sub_self _) he⟩
    by_cases hb : b=0
    · subst b
      obtain ⟨x,hx,y,hy,he⟩ := grid_covers (p-1) s hs ((Nat.sub_le p 1).trans hs') a
      exact ⟨_,mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)),_,
        mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩)), Prod.ext he (sub_self _)⟩
    have hφ : φ a ≠ 1 := by
      intro h
      apply ha
      apply e.injective
      rw [map_zero]
      exact congrArg Additive.ofMul (Units.ext h)
    let u := Units.mk0 (b/(φ a-1)) (div_ne_zero hb (sub_ne_zero.mpr hφ))
    let j := e.symm (Additive.ofMul u)
    have hu : φ j = b/(φ a-1) := by simp [φ,j,u]
    have he : φ (a+j) = φ a * φ j :=
      congrArg (fun x : Additive (ZMod p)ˣ ↦ x.toMul.val) (e.map_add a j)
    refine ⟨_,inc (a+j),_,inc j,Prod.ext (add_sub_cancel_right ..) ?_⟩
    change φ (a+j)-φ j = b
    rw [he, ← sub_one_mul, hu, mul_div_cancel₀ _ (sub_ne_zero.mpr hφ)]
  let crt := ZMod.chineseRemainder
    ((Nat.coprime_self_sub_left (show 1 ≤ p by omega)).mpr (Nat.coprime_one_left _))
  refine ⟨⟨S.map crt.symm.toEquiv.toEmbedding, ?_⟩, ?_⟩
  · intro r
    obtain ⟨x,hx,y,hy,he⟩ := covers (crt r).1 (crt r).2
    refine ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,_,mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
    change crt.symm x - crt.symm y = r
    rw [← map_sub, he]
    exact crt.symm_apply_apply r
  · rw [card_map]
    have g : graph.card ≤ p-1 := card_image_le.trans (by rw [card_univ, ZMod.card])
    have x : gx.card ≤ 2*(s+1) := card_image_le.trans (grid_card ..)
    have y : gy.card ≤ 2*(s+1) := card_image_le.trans (grid_card ..)
    have h := (card_union_le (graph ∪ gx) gy).trans
      (Nat.add_le_add_right (card_union_le graph gx) _)
    dsimp [S,s] at *
    omega

/-- The period can be made arbitrarily large at any prescribed relative size error. -/
theorem arbitrarily_large (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ b : ℕ, L ≤ b ∧ 0 < b ∧ ∃ S : CyclicBasis b, (S.points.card : ℝ) ≤
      (1+ε)*Real.sqrt b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes ((16*(k+1))^2 + L + 4)
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨S,hS⟩ := ruzsa p
  have hp1 : 1 ≤ p := hprime.one_le
  have hp2 : 1 ≤ p-1 := by omega
  have hroot : 16*(k+1) ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hp])
  have hsq := Nat.sqrt_le p
  have herror : k*(4*(p.sqrt+2)) ≤ p-1 := by
    have haux := Nat.mul_le_mul_right p.sqrt hroot
    have haux' := Nat.mul_le_mul_right (k+1) hroot
    have := Nat.sub_add_cancel hp1
    nlinarith only [hsq,haux,haux',hroot,this]
  have hper : p ≤ (p-1)*p := by simpa using Nat.mul_le_mul_right p hp2
  refine ⟨_, by omega, by omega, S, ?_⟩
  have hsqrt : (↑(p-1) : ℝ) ≤ Real.sqrt ((p-1)*p : ℕ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (by nlinarith only [Nat.mul_le_mul_left (p-1) (Nat.sub_le p 1)] :
      (p-1)^2 ≤ (p-1)*p)
  have hεk : 1 ≤ ε*k := by
    have hh := (div_lt_iff₀ hε).mp hk
    nlinarith only [hh]
  have herr : (4 : ℝ)*(p.sqrt+2) ≤ ε*(↑(p-1) : ℝ) := by
    have hi : (k : ℝ)*(4*(p.sqrt+2)) ≤ ↑(p-1) := by exact_mod_cast herror
    nlinarith only [mul_le_mul_of_nonneg_left hi hε.le,
      mul_le_mul_of_nonneg_right hεk (by positivity : (0:ℝ) ≤ 4*(p.sqrt+2))]
  have hc : (S.points.card : ℝ) ≤ ↑(p-1)+4*(p.sqrt+2) := by exact_mod_cast hS
  nlinarith only [hc,herr,hsqrt,mul_le_mul_of_nonneg_left hsqrt hε.le]

end CyclicBasis
end SparseRulers
