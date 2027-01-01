module

public import Ruler170.StripCompact
public import Ruler170.LegTrioB
public import Ruler170.LegTipLoB
public import Ruler170.LegTipHiB
public import Ruler170.LegCapLoB
public import Ruler170.LegCapHiB

/-! Verificación espectral de la fila B del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegB
open Strip
noncomputable section

open Ruler170.Enclose

def tipFace : Face := ⟨15778361294492532736000,
    [-10792399125432892391424,
    52697261354652794880000,
    -58666872992484556800000,
    26125091879465779200000,
    -6232408916557824000000,
    925123198551552000000,
    -93629300989770000000,
    6872686499506640625], tipLo, tipHi⟩

private theorem tipOk : tipFace.matchesGrid trio 1158061378 = true := by decide +kernel

private theorem tipBound : tip trio 16 30 (price 1158061378) := by
  unfold tip
  refine Face.segment tipFace trio 1158061378 tipOk (g:=fun t ↦ shade (t/((16:ℝ)/(30:ℕ))^2))
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (certified tipLoProof0) (certified tipHiProof0)
  intro t
  norm_num [tipFace,eval,shade,eye,Finset.sum_range_succ,Nat.factorial]
  ring

def capFace : Face := ⟨250,
    [79], capLo, capHi⟩

private theorem capOk : capFace.matchesGrid trio 1158061378 = true := by decide +kernel

private theorem capBound : cap trio 16 30 (price 1158061378) := by
  unfold cap
  refine Face.segment capFace trio 1158061378 capOk (g:=fun t ↦ 0.316)
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (certified capLoProof0) (certified capHiProof0)
  intro t
  norm_num [capFace,eval]

theorem interior : ∀ x ∈ Icc (16:ℝ) 30, Approx tab 16 x (price 1158061378) :=
  compact approved (tally.size.trans (by norm_num [fee])) measured (by norm_num) tipBound capBound

end
end Ruler170.FinitePoly.LegB
#check @Ruler170.FinitePoly.LegB.interior
#print axioms Ruler170.FinitePoly.LegB.interior
