module

public import Ruler170.StripCompact
public import Ruler170.LegTrioC
public import Ruler170.LegTipLoC
public import Ruler170.LegTipHiC
public import Ruler170.LegCapLoC
public import Ruler170.LegCapHiC

/-! Verificación espectral de la fila C del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegC
open Strip
noncomputable section

open Ruler170.Enclose

def tipFace : Face := ⟨4510980876418223238281250,
    [-3085510919470064694984375,
    22389194880508405950000000,
    -37041171394147240320000000,
    24512688117160840396800000,
    -8690212463693172572160000,
    1916970223283609586892800,
    -288316115214949815418880,
    31450315864667322318848], tipLo, tipHi⟩

private theorem tipOk : tipFace.matchesGrid trio 269566335 = true := by decide +kernel

private theorem tipBound : tip trio 21 48 (price 269566335) := by
  unfold tip
  refine Face.segment tipFace trio 269566335 tipOk (g:=fun t ↦ shade (t/((21:ℝ)/(48:ℕ))^2))
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (onRange.join (certified tipLoProof0) (onRange.join (certified tipLoProof1) (certified tipLoProof2))) (onRange.join (certified tipHiProof0) (onRange.join (certified tipHiProof1) (certified tipHiProof2)))
  intro t
  norm_num [tipFace,eval,shade,eye,Finset.sum_range_succ,Nat.factorial]
  ring

def capFace : Face := ⟨250,
    [79], capLo, capHi⟩

private theorem capOk : capFace.matchesGrid trio 269566335 = true := by decide +kernel

private theorem capBound : cap trio 21 48 (price 269566335) := by
  unfold cap
  refine Face.segment capFace trio 269566335 capOk (g:=fun t ↦ 0.316)
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (onRange.join (certified capLoProof0) (onRange.join (certified capLoProof1) (certified capLoProof2))) (onRange.join (certified capHiProof0) (onRange.join (certified capHiProof1) (certified capHiProof2)))
  intro t
  norm_num [capFace,eval]

theorem interior : ∀ x ∈ Icc (21:ℝ) 48, Approx tab 21 x (price 269566335) :=
  compact approved (tally.size.trans (by norm_num [fee])) measured (by norm_num) tipBound capBound

end
end Ruler170.FinitePoly.LegC
#check @Ruler170.FinitePoly.LegC.interior
#print axioms Ruler170.FinitePoly.LegC.interior
