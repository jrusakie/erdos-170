module

public import Ruler170.SmoothAverage

/-! El recorte no toca los ejes. Reducción a un precio estático y un coste de traslaciones. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Ruler170.Stationary

theorem shrink {b w : ℝ} (hb : b ≤ b₀) (hw : w ∈ Icc (0:ℝ) 0.055) (f g : Test) :
    Shares.gap.cost chosen (screen b w f g) ≤
      Shares.gap.cost chosen (screen b 0.055 f g) := by
  let L := screen b w f g
  let R := screen b 0.055 f g
  have E {x : ℝ} (hx : x ∈ Icc (b-w) (1+w)) : L x = R x := by
    have H : x ∈ Icc (b-0.055) (1+0.055) :=
      ⟨by linarith only [hx.1,hw.2],by linarith only [hx.2,hw.2]⟩
    simp only [L,R,screen,lo,hi,indicator_of_mem hx,indicator_of_mem H]
  have F (q : ℝ → ℝ) (a : ∀ x ∉ Ioo b₀ 1, q x = 0) : dot q L = dot q R := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change q x * L x = q x * R x
    by_cases e : x ∈ Ioo b₀ 1
    · rw [E (show x ∈ Icc (b-w) (1+w) from
        ⟨by linarith only [e.1,hb,hw.1],by linarith only [e.2,hw.1]⟩)]
    rw [a x e,zero_mul,zero_mul]
  have h : Signal L := screen_ok _ _ _ _
  have j : Signal R := screen_ok _ _ _ _
  have W : Spectral.weight L ≤ Spectral.weight R := by
    refine integral_mono h.regular.second j.regular.second fun x ↦ ?_
    by_cases hx : x ∈ Icc (b-w) (1+w)
    · rw [E hx]
    have K : L x = 0 := by simp [L,screen,lo,hi,hx]
    rw [K,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  change Shares.gap.cost chosen L ≤ Shares.gap.cost chosen R
  rw [Share.cost,Share.cost,chosen.energy h,chosen.energy j,F chosen.u (fun _ a ↦ (outside a).1),
    F chosen.v (fun _ a ↦ (outside a).2)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (sub_le_sub W le_rfl) le_rfl) (by norm_num [Shares.gap]))

def rawRadius (t : ℝ) := min (0.01884+6*t) 0.75384

def Raw (u : Front) : Prop := ∀ t ∈ Ioo (0:ℝ) u.b,
  Shares.gap.cost chosen (screen u.b 0.055 (leftBase u t) (rightBase u t)) ≤ rawRadius t ^ 2

def Moves (u : Front) : Prop := ∀ t ∈ Ioo (0:ℝ) u.b, ∀ w ∈ Icc (0:ℝ) 0.055,
  Budget u.b w (leftBase u t) (rightBase u t)

theorem split {u : Front} (hb : u.b ≤ b₀) {k : Tilt} (p : Profiles k) (v : p.Even)
    (h : LightProfile p) (e : Raw u) (m : Moves u) : BaseBound u p := by
  intro t ht
  have J : 0 < rawRadius t := lt_min (by linarith only [ht.1]) (by norm_num)
  have D : Shares.gap.price chosen (plain p u.b (leftBase u t) (rightBase u t)) ≤
      rawRadius t ^ 2 := by
    rw [plain_price]
    exact (shrink hb ⟨p.nonneg,p.cap⟩ _ _).trans (e t ht)
  have A := plain_ok p u.b (leftBase u t) (rightBase u t)
  have C := base_valid u p t
  have K : Shares.Valid (baseSignals u p t - plain p u.b (leftBase u t) (rightBase u t)) :=
    fun i ↦ (C i).sub (A i)
  have H := gap_increment A K J (by norm_num : (0:ℝ)<0.0461)
    D (averaged p v h (m t ht p.width ⟨p.nonneg,p.cap⟩))
  rw [add_sub_cancel,show rawRadius t + 0.0461 = baseRadius t by
    unfold rawRadius baseRadius
    rw [← min_add_add_right]
    congr 1 <;> ring] at H
  exact H

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.shrink
#check @Smooth.split
#print axioms Smooth.shrink
#print axioms Smooth.split
