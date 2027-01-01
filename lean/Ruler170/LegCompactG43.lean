module

public import Ruler170.StripCompact
public import Ruler170.LegTrioG43
public import Ruler170.LegTipLoG43
public import Ruler170.LegTipHiG43

/-! Verificación espectral de la fila G43 del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegG43
open Strip
noncomputable section

open Ruler170.Enclose

def tipFace : Face := ⟨9466031872930109581646260102716363281250,
    [-6474765801084194953846041910257992484375,
    19465833385623275150800331516284800000000,
    -13343101399592599333561324700958720000000,
    3658478965330142953397900325106483200000,
    -537375133529345347007980285942824960000,
    49113409834603452427943286532158259200,
    -3060491564049675576015612591294382080,
    138319951961718897950047277460488192], tipLo, tipHi⟩

private theorem tipOk : tipFace.matchesGrid trio 79841399 = true := by decide +kernel

private theorem tipBound : tip trio 43.5 64 (price 79841399) := by
  unfold tip
  refine Face.segment tipFace trio 79841399 tipOk (g:=fun t ↦ shade (t/((43.5:ℝ)/(64:ℕ))^2))
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (certified tipLoProof0) (certified tipHiProof0)
  intro t
  norm_num [tipFace,eval,shade,eye,Finset.sum_range_succ,Nat.factorial]
  ring

private theorem capBound : cap trio 43.5 64 (price 79841399) := by
  intro t h
  norm_num [Set.mem_Icc] at h

theorem interior : ∀ x ∈ Icc (43.5:ℝ) 64, Approx tab 43.5 x (price 79841399) :=
  compact approved (tally.size.trans (by norm_num [fee])) measured (by norm_num) tipBound capBound

end
end Ruler170.FinitePoly.LegG43
#check @Ruler170.FinitePoly.LegG43.interior
#print axioms Ruler170.FinitePoly.LegG43.interior
