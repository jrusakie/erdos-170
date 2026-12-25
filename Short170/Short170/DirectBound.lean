module

public import Short170.LayerCount

/-! # A finite, all-integer lower bound with no measure hypothesis -/
@[expose] public section
open Finset AutocorrRulers.CarryFolding
namespace Ruler170.FiniteBound

theorem distribute {m H : ℕ} (hm : 0 < m) (hH : 0 < H) (L : ℕ)
    (w : Fin m → ℕ) (hw : ∑ i, w i ≤ H) :
    ∃ a ∈ finAntidiagonal m (L+m), ∀ i, L*w i ≤ H*a i := by
  let v (i : Fin m) := L*w i/H + 1
  have h : ∑ i, (L*w i/H) ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ hH
    rw [sum_mul]
    apply (sum_le_sum (s:=univ) (fun i _ ↦ Nat.div_mul_le_self (L*w i) H)).trans
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ hw
  have hv : ∑ i, v i ≤ L+m := by
    unfold v
    simpa [sum_add_distrib] using Nat.add_le_add_right h m
  let z : Fin m := ⟨0,hm⟩
  let a (i : Fin m) := v i + if i=z then L+m-(∑ j, v j) else 0
  refine ⟨a,?_,fun i ↦ ?_⟩
  · rw [mem_finAntidiagonal]
    simp only [a,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    omega
  · have hh : L*w i < H*v i := by
      rw [mul_comm H]
      unfold v
      rw [add_mul,one_mul]
      exact Nat.lt_div_mul_add hH
    exact hh.le.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem integer_round {m k H q : ℕ} (hm : 0 < m) (hH : 0 < H) (L : ℕ)
    (w : Fin m → ℕ) (hw : ∑ i, w i ≤ H)
    (hl : ∀ d, d ≤ k → q ≤ lag w d) :
    L^2*q ≤ H^2*statistic m k (L+m) := by
  obtain ⟨a,ha,he⟩ := distribute hm hH L w hw
  let f (z : Fin m → ℕ) := (range (k+1)).inf' nonempty_range_add_one (lag z)
  obtain ⟨d,hd,hd'⟩ := exists_mem_eq_inf' (show (range (k+1)).Nonempty from nonempty_range_add_one) (lag a)
  have hq := hl _ (Nat.le_of_lt_succ (mem_range.mp hd))
  apply (Nat.mul_le_mul_left (L^2) hq).trans
  apply le_trans _ (Nat.mul_le_mul_left (H^2) (le_sup (f:=f) ha))
  change _ ≤ H^2*((range (k+1)).inf' nonempty_range_add_one (lag a))
  rw [hd']
  unfold lag
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  let x : Fin m := ⟨i,i.isLt.trans_le (Nat.sub_le ..)⟩
  let y : Fin m := ⟨i.val+d,by have := i.isLt; omega⟩
  change L^2*(w x*w y) ≤ H^2*(a x*a y)
  simpa only [sq,mul_mul_mul_comm] using Nat.mul_le_mul (he x) (he y)

theorem direct {N t : ℕ} {A : Finset ℕ} (ht : 2 ≤ t)
    (hA : IsCompleteRestrictedRuler N A) :
    t^5*(t-1)^3*(N/(t^3-t)) ≤ A.card^2*count t := by
  by_cases hn : N=0
  · simp [hn]
  have hN : 0 < N := by omega
  obtain ⟨x,hx,_⟩ := hA.2 1 Nat.zero_lt_one hN
  have ha := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have hm : 2*t ≤ t^3 := by
    have := Nat.mul_le_mul_right t (show 2 ≤ t^2 by nlinarith)
    simpa only [pow_succ] using this
  let s := t^3-t
  let k := t^3-2*t+1
  have ht0 : 0<t := by omega
  have hs : 0<s := by unfold s; omega
  have eq : s+t=t^3 := by unfold s; omega
  let L := t^3*(t-1)
  have hL : L+(s+t)=t^4 := by
    unfold L
    rw [eq,← Nat.mul_succ,show (t-1).succ=t by omega]
    ring
  have hh := integer_round (k:=k) (show 0<s+t by omega)
    (Nat.mul_pos ht0 ha) L _ (budget s N t A)
    (fun d hd ↦ layers hs hN hA (by unfold k at hd; unfold s; omega : d+t ≤ s+1))
  rw [hL,eq,mul_pow t A.card] at hh
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ht0 2)
  rw [← Nat.mul_assoc (t^2) (A.card^2)]
  refine le_trans (le_of_eq ?_) hh
  unfold L s
  ring

end Ruler170.FiniteBound
#print axioms Ruler170.FiniteBound.direct
