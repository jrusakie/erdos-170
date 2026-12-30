module

public import Ruler170.ReservePitch
public import Ruler170.ReserveZLoRows
public import Ruler170.ReserveZHiRows
public import Ruler170.ReserveTLoRows
public import Ruler170.ReserveTHiRows

/-! Los cuatro límites lineales se refieren al nudo móvil, no al racional de la tabla. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



open Ruler170.Jets Gap Gap.Curve

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem band_values {x : ℝ} (h : x ∈ Icc 0 u.b) :
    (-3.856256886 - 9.1573*(u.b-x) ≤ u.zeta.val x ∧
     u.zeta.val x ≤ -3.856256885 - 4.65*(u.b-x)) ∧
    (-3.310271987 - 8.83*(u.b-x) ≤ (tau u).val x ∧
     (tau u).val x ≤ -3.310271986 - 6.7*(u.b-x)) := by
  obtain ⟨_,S⟩ := d.stationary
  have E := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have h' : x ∈ Icc 0 b₀ := ⟨h.1,by linarith only [h.2,E.1]⟩
  have F := ref_close d h
  have p := test_bias (-335625688582) 91573 zTrack_eq
    ZLo.arithmetic ZLo.propagated ZLo.small ZLo.last h'
  have r := test_bias (-435625688580) 46500 zTrack_eq
    ZHi.arithmetic ZHi.propagated ZHi.small ZHi.last h'
  have q := test_bias (-281027198657) 88300 tTrack_eq
    TLo.arithmetic TLo.propagated TLo.small TLo.last h'
  have t := test_bias (-381027198655) 67000 tTrack_eq
    THi.arithmetic THi.propagated THi.small THi.last h'
  push_cast at p r q t
  exact ⟨⟨by linarith only [(abs_le.mp p).1,(abs_le.mp F.1).1,E.2.1],
    by linarith only [(abs_le.mp r).2,(abs_le.mp F.1).2,E.1]⟩,
    ⟨by linarith only [(abs_le.mp q).1,(abs_le.mp F.2).1,E.2.1],
    by linarith only [(abs_le.mp t).2,(abs_le.mp F.2).2,E.1]⟩⟩

theorem jump_size :
    u.zeta.val u.b ∈ Icc (-3.856256886:ℝ) (-3.856256885) ∧
    u.cross.val u.b ∈ Icc (3.310271986:ℝ) 3.310271987 := by
  obtain ⟨p,q⟩ := band_values d (x := u.b) ⟨(AtZero.start d).le,le_rfl⟩
  have E : u.cross.val u.b + (tau u).val u.b = 0 := by
    rw [tau_val]
    exact AtZero.extended d u.b le_rfl
  simp only [sub_self,mul_zero,sub_zero] at p q
  exact ⟨p,by constructor <;> linarith only [E,q]⟩

theorem drift_size {x : ℝ} (h : x ∈ Icc 0 u.b) :
    (4.65*(u.b-x)-1e-9 ≤ u.zeta.val u.b-u.zeta.val x ∧
      u.zeta.val u.b-u.zeta.val x ≤ 9.1573*(u.b-x)+1e-9) ∧
    (6.7*(u.b-x)-1e-9 ≤ -((tau u).val x + u.cross.val u.b) ∧
      -((tau u).val x + u.cross.val u.b) ≤ 8.83*(u.b-x)+1e-9) := by
  obtain ⟨⟨f,g⟩,⟨r,s⟩⟩ := jump_size d
  obtain ⟨p,q⟩ := band_values d h
  exact ⟨by constructor <;> linarith only [f,g,p],by constructor <;> linarith only [r,s,q]⟩

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.band_values
#check @Reserve.jump_size
#check @Reserve.drift_size
#print axioms Reserve.band_values
#print axioms Reserve.jump_size
#print axioms Reserve.drift_size
