module

public import Short170.Algorithm
public import AutocorrRulers.CarryFolding
public import Mathlib.Tactic

/-!
# An integer inequality for every finite ruler

For a fixed grid of s+1 sites, scale the marks down by s/N and round down.
At radius u about lag d, a centered integer interval of length 2u ⌊N/s⌋
has all its representatives in pairs at grid distance between d-u and d+u.
The center is ⌊d N/s⌋, not d ⌊N/s⌋. This distinction preserves the top edge.
-/
@[expose] public section
open Finset AutocorrRulers.CarryFolding
namespace Ruler170.FiniteBound

def bucket (s N x : ℕ) := x*s/N

def offset (s N d u r : ℕ) : ℤ :=
  (d*N/s : ℕ) + (r:ℤ) + 1 - (u*(N/s) : ℕ)

theorem bucket_le {s N x : ℕ} (hx : x ≤ N) : bucket s N x ≤ s := by
  apply Nat.div_le_of_le_mul
  simpa only [mul_comm] using Nat.mul_le_mul_right s hx

theorem band {s N d u r : ℕ} (hs : 0 < s)
    (hr : r < 2*u*(N/s)) :
    ((d:ℤ)-u)*N ≤ offset s N d u r*s ∧ offset s N d u r*s ≤ ((d:ℤ)+u)*N := by
  have hc : ((d*N/s:ℕ):ℤ)*s ≤ (d:ℤ)*N := by exact_mod_cast Nat.div_mul_le_self (d*N) s
  have hc' : (d:ℤ)*N < (((d*N/s:ℕ):ℤ)+1)*s := by
    exact_mod_cast (show d*N < (d*N/s+1)*s by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hs)
  have hq : ((u*(N/s):ℕ):ℤ)*s ≤ (u:ℤ)*N := by
    have := Nat.mul_le_mul_left u (Nat.div_mul_le_self N s)
    rw [← Nat.mul_assoc] at this
    exact_mod_cast this
  have h : ((r:ℤ)+1)*s ≤ 2*((u*(N/s):ℕ):ℤ)*s := by
    have hh := Nat.mul_le_mul_right s hr
    rw [Nat.mul_assoc 2] at hh
    exact_mod_cast hh
  have hn : (0:ℤ) ≤ r*s := by positivity
  unfold offset
  constructor <;> linarith only [hc,hc',hq,h,hn]

theorem signed {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : IsCompleteRestrictedRuler N A)
    {j : ℤ} (hj : -(N:ℤ) ≤ j) (hj' : j ≤ N) :
    ∃ x ∈ A, ∃ y ∈ A, (y:ℤ)-x=j := by
  rcases lt_trichotomy j 0 with h|rfl|h
  · obtain ⟨y,hy,hx⟩ := hA.2 (-j).toNat (by omega) (by omega)
    exact ⟨_,hx,_,hy,by omega⟩
  · obtain ⟨x,hx,_⟩ := hA.2 1 Nat.zero_lt_one hN
    exact ⟨_,hx,_,hx,by omega⟩
  · obtain ⟨x,hx,hy⟩ := hA.2 j.toNat (by omega) (by omega)
    exact ⟨_,hx,_,hy,by omega⟩

private theorem floor_bounds (s x : ℕ) {N : ℕ} (h : 0 < N) :
    (bucket s N x:ℤ)*N ≤ (x:ℤ)*s ∧ (x:ℤ)*s < ((bucket s N x:ℤ)+1)*N := by
  unfold bucket
  exact ⟨by exact_mod_cast Nat.div_mul_le_self (x*s) N,
    by exact_mod_cast (show x*s < (x*s/N+1)*N by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add h)⟩

theorem snapped {s N d u r : ℕ} {A : Finset ℕ}
    (hs : 0 < s) (hN : 0 < N) (hA : IsCompleteRestrictedRuler N A)
    (hu : d+u ≤ s) (hr : r < 2*u*(N/s)) :
    ∃ x ∈ A, ∃ y ∈ A, (y:ℤ)-x=offset s N d u r ∧
      bucket s N y ≤ bucket s N x + d + u ∧
      bucket s N x + d ≤ bucket s N y + u := by
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  have hn' : (0:ℤ) < N := by exact_mod_cast hN
  obtain ⟨lo,hi⟩ := band (d:=d) hs hr
  have hh : (d:ℤ)+u ≤ s := by exact_mod_cast hu
  have h₁ : -(N:ℤ) ≤ offset s N d u r := by
    apply le_of_mul_le_mul_right _ hs'
    have h := mul_le_mul_of_nonneg_right (show -(s:ℤ) ≤ d-u by omega) hn'.le
    linarith only [lo,h]
  have h₂ : offset s N d u r ≤ (N:ℤ) := by
    apply le_of_mul_le_mul_right _ hs'
    linarith only [hi,mul_le_mul_of_nonneg_right hh hn'.le]
  obtain ⟨x,hx,y,hy,he⟩ := signed hN hA h₁ h₂
  refine ⟨x,hx,y,hy,he,?_,?_⟩ <;> rw [←he] at lo hi <;>
    obtain ⟨lx,ux⟩ := floor_bounds s x hN <;> obtain ⟨ly,uy⟩ := floor_bounds s y hN
  · by_contra! h
    have h' : (bucket s N x:ℤ)+d+u+1 ≤ bucket s N y := by omega
    linarith only [ly,ux,hi,mul_le_mul_of_nonneg_right h' hn'.le]
  · by_contra! h
    have h' : (bucket s N y:ℤ)+u+1 ≤ (bucket s N x:ℤ)+d := by omega
    linarith only [lx,uy,lo,mul_le_mul_of_nonneg_right h' hn'.le]

end Ruler170.FiniteBound
