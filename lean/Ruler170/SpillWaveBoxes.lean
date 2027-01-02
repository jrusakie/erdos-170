module

public import Ruler170.SpillWaveStart

/-! Cotas del perfil de distancia en los intervalos de integración. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

open Enclose Exact.Short Stationary Stationary.Solution

theorem dual20 : dual.check (20*10^43) (25*10^43) ⟨242000,400000⟩ 4 = true := by
  decide +kernel

theorem dual25 : dual.check (25*10^43) (40*10^43) ⟨362000,810000⟩ 4 = true := by
  decide +kernel

theorem dual40 : dual.check (40*10^43) (50*10^43) ⟨770000,1063000⟩ 4 = true := by
  decide +kernel

theorem dual50 : dual.check (50*10^43) (55*10^43) ⟨850000,1170000⟩ 4 = true := by
  decide +kernel

theorem dual55 : dual.check (55*10^43) (60*10^43) ⟨850000,1240000⟩ 4 = true := by
  decide +kernel

theorem dual85 : dual.check (85*10^43) (100*10^43) ⟨750000,1170000⟩ 4 = true := by
  decide +kernel

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem wave1602 : Boxed (wave u) 0.08 0.1602 0.641 :=
  fun _ e ↦ start_wave d ⟨le_trans (by norm_num) e.1,e.2⟩

theorem wave2000 : Boxed (wave u) 0.1602 0.2 0.53 :=
  fun _ e ↦ jump d ⟨(begin_bound d).2.trans e.1,e.2⟩

theorem wave8500 : Boxed (wave u) 0.6 0.85 0.71 := by
  intro x hx
  have E : x ∈ Icc b₀ 1 :=
    ⟨le_trans (by norm_num [b₀]) hx.1,hx.2.trans (by norm_num)⟩
  have C := v_range _ E
  apply wave_on d ⟨by linarith only [hx.1,(begin_bound d).2],E.2⟩ <;> rw [max_eq_right E.1]
  · exact le_trans (by norm_num) C.1
  exact C.2.trans (by norm_num)

theorem wave2500 : Boxed (wave u) 0.2 0.25 0.445 := by
  intro x hx
  apply wave_box d dual20 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (20*10^43) = 0.2 by norm_num [edge,B],
    show edge (25*10^43) = 0.25 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave3000 : Boxed (wave u) 0.25 0.3 0.325 := by
  intro x hx
  apply wave_box d dual25 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (25*10^43) = 0.25 by norm_num [edge,B],
    show edge (40*10^43) = 0.4 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave4000 : Boxed (wave u) 0.3 0.4 0.325 := by
  intro x hx
  apply wave_box d dual25 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (25*10^43) = 0.25 by norm_num [edge,B],
    show edge (40*10^43) = 0.4 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave4600 : Boxed (wave u) 0.4 0.46 0.47 := by
  intro x hx
  apply wave_box d dual40 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (40*10^43) = 0.4 by norm_num [edge,B],
    show edge (50*10^43) = 0.5 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave5000 : Boxed (wave u) 0.46 0.5 0.47 := by
  intro x hx
  apply wave_box d dual40 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (40*10^43) = 0.4 by norm_num [edge,B],
    show edge (50*10^43) = 0.5 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave5500 : Boxed (wave u) 0.5 0.55 0.58 := by
  intro x hx
  apply wave_box d dual50 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (50*10^43) = 0.5 by norm_num [edge,B],
    show edge (55*10^43) = 0.55 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave6000 : Boxed (wave u) 0.55 0.6 0.65 := by
  intro x hx
  apply wave_box d dual55 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (55*10^43) = 0.55 by norm_num [edge,B],
    show edge (60*10^43) = 0.6 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

theorem wave10000 : Boxed (wave u) 0.85 1 0.58 := by
  intro x hx
  apply wave_box d dual85 _ ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩
    (by norm_num) (by norm_num)
  rw [show edge (85*10^43) = 0.85 by norm_num [edge,B],
    show edge (100*10^43) = 1 by norm_num [edge,B]]
  exact ⟨le_trans (by norm_num) hx.1,hx.2.trans (by norm_num)⟩

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.wave1602
#check @Wide.wave2500
#check @Wide.wave8500
#check @Wide.wave10000
#print axioms Wide.wave1602
#print axioms Wide.wave2500
#print axioms Wide.wave8500
#print axioms Wide.wave10000
