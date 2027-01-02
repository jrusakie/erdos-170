module

public import SparseRulers.CyclicBasis
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! # Near-optimal digit sets with a shared outgoing carry -/

namespace SparseRulers

open Finset

def Measures (P : Finset ℕ) (d : ℤ) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, (x : ℤ)-y = d

/-- The ordinary difference for a fine digit may depend on the incoming bit. Off the exceptional
set one outgoing bit works for both incoming bits. -/
structure CarryDigits (b : ℕ) where
  points : Finset ℕ
  bad : Finset ℕ
  bounded : ∀ x ∈ points, x < b
  total : ∀ r < b, ∀ e : ℕ, e ≤ 1 → ∃ c : ℕ, c ≤ 1 ∧
    Measures points ((r : ℤ)+e-b*c)
  shared : ∀ r < b, r ∉ bad → ∃ c : ℕ, c ≤ 1 ∧ ∀ e : ℕ, e ≤ 1 →
    Measures points ((r : ℤ)+e-b*c)

namespace CarryDigits

def shift (b t u : ℕ) : ℕ := if u+t < b then u+t else u+t-b

private theorem mod_once {n b : ℕ} (h : n < b+b) :
    n % b = if n < b then n else n-b := by
  split
  next h' => exact Nat.mod_eq_of_lt h'
  next h' => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem val_shift {b : ℕ} [NeZero b] (u : ZMod b) {t : ℕ} (ht : t < b) :
    (u+t).val = shift b t u.val := by
  have he : u+(t : ZMod b) = ((u.val+t : ℕ) : ZMod b) := by simp
  rw [he, ZMod.val_natCast, mod_once (by have := u.val_lt; omega)]
  rfl

private theorem three_cuts {b k u v : ℕ} (hk : 4*k ≤ b) (hu : u < b) (hv : v < b) :
    ∃ i : Fin 3, shift b (i.val*k) u + k < b ∧ shift b (i.val*k) v + k < b := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [shift, Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul,
    show (2 : Fin 3).val = 2 from rfl, if_pos hu, if_pos hv] at h0 h1 h2
  split_ifs at * <;> omega

def shifted {b : ℕ} (S : CyclicBasis b) (t : ℕ) : Finset ℕ :=
  S.points.image fun u : ZMod b ↦ (u+(t : ZMod b)).val

private theorem start {b : ℕ} (S : CyclicBasis b) (d : ℕ) :
    ∃ y ∈ S.points, y+(d : ZMod b) ∈ S.points := by
  obtain ⟨x,hx,y,hy,hd⟩ := S.covers d
  exact ⟨y,hy,by rwa [show y+(d : ZMod b) = x by rw [← hd]; abel]⟩

private theorem shifted_pair {b : ℕ} [NeZero b] (S : CyclicBasis b) {y : ZMod b}
    (hy : y ∈ S.points) (d t : ℕ) (hx : y+(d : ZMod b) ∈ S.points) :
    ((y+t).val+d) % b ∈ shifted S t ∧ (y+t).val ∈ shifted S t := by
  refine ⟨mem_image.mpr ⟨_, hx, ?_⟩, mem_image.mpr ⟨_,hy,rfl⟩⟩
  change (y+d+t).val = _
  rw [← ZMod.val_natCast]
  congr 1
  simp [add_assoc, add_comm, add_left_comm]

private theorem first_block {b : ℕ} (hb : 8 ≤ b) (S : CyclicBasis b) :
    ∃ P : CarryDigits b, P.points.card ≤ S.points.card ∧ 24*P.bad.card ≤ 23*b := by
  classical
  haveI : NeZero b := ⟨by omega⟩
  let k := b/4
  have hk : 4*k ≤ b := Nat.mul_div_le b 4
  choose lo hlo hhi using start S
  let good (i : Fin 3) := (range k).filter fun r ↦
    shift b (i.val*k) (lo r).val + k < b ∧ shift b (i.val*k) (lo (r+1)).val + k < b
  have sub : range k ⊆ good 0 ∪ good 1 ∪ good 2 := by
    intro r hr
    obtain ⟨i,hi⟩ := three_cuts hk (lo r).val_lt (lo (r+1)).val_lt
    have hg : r ∈ good i := mem_filter.mpr ⟨hr,hi⟩
    fin_cases i <;> simp_all
  have hsum := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hsum
  obtain ⟨i,hg⟩ : ∃ i : Fin 3, k ≤ 3*(good i).card := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    omega
  let t := i.val*k
  have ht : t < b := by
    dsimp [t]
    have := i.isLt
    nlinarith [Nat.mul_le_mul_right k (show i.val ≤ 2 by omega)]
  let P := shifted S t
  have bound (x : ℕ) (hx : x ∈ P) : x < b := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ZMod.val_lt (u+(t : ZMod b))
  let bad := range b \ good i
  refine ⟨{ points := P, bad := bad, bounded := bound, total := ?_, shared := ?_ },
    card_image_le, ?_⟩
  · intro r hr e he
    let y := (lo (r+e) + (t : ZMod b)).val
    have hy : y < b := ZMod.val_lt _
    obtain ⟨h1,h0⟩ := shifted_pair S (hlo (r+e)) (r+e) t (hhi (r+e))
    change (y+(r+e))%b ∈ P at h1
    rw [mod_once (by omega)] at h1
    split at h1
    · exact ⟨0,by decide, _,h1,_,h0,by push_cast; ring⟩
    next h =>
      exact ⟨1,by decide, _,h1,_,h0,by change (↑(y+(r+e)-b) : ℤ)-y = _; omega⟩
  · intro r hr hn
    have hgood : r ∈ good i := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨mem_range.mpr hr,h⟩)
    obtain ⟨hrk,h0,h1⟩ := mem_filter.mp hgood
    have hr' := mem_range.mp hrk
    refine ⟨0,by decide, fun e he ↦ ?_⟩
    have hstart : shift b t (lo (r+e)).val + k < b := by
      interval_cases e <;> simpa [t] using ‹_›
    obtain ⟨hx,hy⟩ := shifted_pair S (hlo (r+e)) (r+e) t (hhi (r+e))
    have hfit : (lo (r+e) + (t : ZMod b)).val + (r+e) < b := by
      rw [val_shift _ ht]; omega
    rw [Nat.mod_eq_of_lt hfit] at hx
    exact ⟨_,hx,_,hy,by push_cast; ring⟩
  · have hsub : good i ⊆ range b := (filter_subset ..).trans (range_mono (by omega))
    dsimp [bad]
    rw [card_sdiff_of_subset hsub, card_range]
    have := card_le_card hsub
    rw [card_range] at this
    dsimp [k] at hg
    omega

def concatenate (b : ℕ) (H L : Finset ℕ) : Finset ℕ :=
  (H ×ˢ L).image fun z ↦ z.1*b+z.2

private theorem append_mem {b u t : ℕ} {H L : Finset ℕ} (hu : u ∈ H) (ht : t ∈ L) :
    u*b+t ∈ concatenate b H L := mem_image.mpr ⟨(u,t),mem_product.mpr ⟨hu,ht⟩,rfl⟩

private theorem append_difference {H L : Finset ℕ} {v b r s e k c : ℕ}
    (h : Measures H ((r : ℤ)+k-v*c)) (l : Measures L ((s : ℤ)+e-b*k)) :
    Measures (concatenate b H L) ((r*b+s : ℕ)+ (e : ℤ) - (v*b : ℕ)*c) := by
  obtain ⟨a,ha,a',ha',he⟩ := h
  obtain ⟨z,hz,z',hz',ze⟩ := l
  refine ⟨_,append_mem ha hz,_,append_mem ha' hz',?_⟩
  push_cast
  linear_combination (b : ℤ)*he + ze

def combine {v b : ℕ} (H : CarryDigits v) (L : CarryDigits b) (hb : 0 < b) :
    CarryDigits (v*b) where
  points := concatenate b H.points L.points
  bad := concatenate b H.bad L.bad
  bounded := by
    intro x hx
    obtain ⟨⟨u,t⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,ht⟩ := mem_product.mp hu
    have h := Nat.mul_le_mul_right b (show u+1 ≤ v from H.bounded _ hu)
    have h' := L.bounded _ ht
    change u*b+t < v*b
    nlinarith only [h,h']
  total := by
    intro d hd e he
    have hr := (Nat.div_lt_iff_lt_mul hb).mpr hd
    have hs := Nat.mod_lt d hb
    obtain ⟨k,hk,hlo⟩ := L.total _ hs e he
    obtain ⟨c,hc,hhi⟩ := H.total _ hr k hk
    have heq : d/b*b + d%b = d := by rw [Nat.mul_comm, Nat.div_add_mod]
    exact ⟨c,hc,by simpa only [heq] using append_difference hhi hlo⟩
  shared := by
    intro d hd hn
    have hr := (Nat.div_lt_iff_lt_mul hb).mpr hd
    have hs := Nat.mod_lt d hb
    have heq : d/b*b + d%b = d := by rw [Nat.mul_comm, Nat.div_add_mod]
    by_cases hh : d/b ∈ H.bad
    · have hl : d%b ∉ L.bad := fun h ↦ hn (heq ▸ append_mem hh h)
      obtain ⟨k,hk,hlo⟩ := L.shared _ hs hl
      obtain ⟨c,hc,hhi⟩ := H.total _ hr k hk
      exact ⟨c,hc,fun e he ↦ by simpa only [heq] using append_difference hhi (hlo e he)⟩
    · obtain ⟨c,hc,hhi⟩ := H.shared _ hr hh
      refine ⟨c,hc,fun e he ↦ ?_⟩
      obtain ⟨k,hk,hlo⟩ := L.total _ hs e he
      simpa only [heq] using append_difference (hhi k hk) hlo

private theorem iterate {b : ℕ} (P : CarryDigits b) (hb : 0 < b) (a : ℕ) :
    ∃ Q : CarryDigits (b^a), Q.points.card ≤ P.points.card^a ∧ Q.bad.card ≤ P.bad.card^a := by
  induction a with
  | zero =>
    refine ⟨{points := {0}, bad := {0}, bounded := ?_, total := ?_, shared := ?_}, by simp⟩
    · simp
    · intro r hr e he
      have : r = 0 := by simpa using hr
      exact ⟨e,he,0,by simp,0,by simp,by simp [this]⟩
    · simp
  | succ a ih =>
    obtain ⟨H,hp,hbad⟩ := ih
    rw [pow_succ, pow_succ, pow_succ]
    have bound (S T : Finset ℕ) : (concatenate b S T).card ≤ S.card*T.card :=
      card_image_le.trans_eq (card_product ..)
    exact ⟨combine H P hb, (bound _ _).trans (Nat.mul_le_mul_right _ hp),
      (bound _ _).trans (Nat.mul_le_mul_right _ hbad)⟩

private theorem pow_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    (1+u)^n ≤ 1 + u*3^n := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hthree : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+u),
      mul_le_mul_of_nonneg_left hthree hu,
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hu (by positivity : (0 : ℝ) ≤ 3^n))]

private theorem sqrt_power (b a : ℕ) : Real.sqrt ((b^a : ℕ) : ℝ) = (Real.sqrt b)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- Synchronized representatives and small cardinality at any fixed tolerance and minimum period. -/
theorem arbitrarily_large (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ v : ℕ, L ≤ v ∧ 0 < v ∧ ∃ P : CarryDigits v,
      (P.points.card : ℝ) ≤ (1+ε)*Real.sqrt v ∧ (P.bad.card : ℝ) ≤ ε*v := by
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (23/24 : ℝ) < 1)
  let n := a+1
  let u := min 1 (ε/3^n)
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  obtain ⟨b,hbL,hb,S,hS⟩ := CyclicBasis.arbitrarily_large u hu (max 8 L)
  obtain ⟨P,hP,hbad⟩ := first_block ((le_max_left ..).trans hbL) S
  obtain ⟨Q,hQ,hQbad⟩ := iterate P hb n
  have hbpow : b ≤ b^n := Nat.le_self_pow (Nat.succ_ne_zero _) _
  refine ⟨b^n, (le_max_right ..).trans (hbL.trans hbpow), pow_pos hb _, Q, ?_, ?_⟩
  · have hc : (P.points.card : ℝ) ≤ (1+u)*Real.sqrt b := (by exact_mod_cast hP : _ ≤ _).trans hS
    have huv : u*3^n ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    calc
      _ ≤ (P.points.card : ℝ)^n := by exact_mod_cast hQ
      _ ≤ ((1+u)*Real.sqrt b)^n := pow_le_pow_left₀ (by positivity) hc _
      _ = (1+u)^n * Real.sqrt ((b^n : ℕ) : ℝ) := by rw [mul_pow, sqrt_power]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_error hu.le (min_le_left ..) n).trans
        (add_le_add_right huv _)) (Real.sqrt_nonneg _)
  · have hn : (23/24 : ℝ)^n ≤ ε := by
      dsimp [n]
      rw [pow_succ]
      nlinarith only [ha, show (0:ℝ) ≤ (23/24)^a by positivity]
    have hh : (P.bad.card : ℝ) ≤ (23/24)*(b : ℝ) := by
      have he : (24:ℝ)*P.bad.card ≤ 23*b := by exact_mod_cast hbad
      linarith
    calc
      _ ≤ (P.bad.card : ℝ)^n := by exact_mod_cast hQbad
      _ ≤ ((23/24)*(b : ℝ))^n := pow_le_pow_left₀ (by positivity) hh _
      _ ≤ ε*((b^n : ℕ) : ℝ) := by rw [mul_pow,Nat.cast_pow]; gcongr

end CarryDigits
end SparseRulers
