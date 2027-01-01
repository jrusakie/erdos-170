module

public import Ruler170.StripCompact
public import Ruler170.LegGridG80c
public import Ruler170.LegTipLoG80c
public import Ruler170.LegTipHiG80c

/-! Verificación espectral de la fila G80c del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegG80c
open Strip
noncomputable section

open Ruler170.Enclose

def tipFace : Face := ⟨91842150400000000000000000000000,
    [-62820030873600000000000000000000,
    159013203148800000000000000000000,
    -91770494867251200000000000000000,
    21185218740104939520000000000000,
    -2619968435439227832960000000000,
    201606571107048581746272000000,
    -10577472031832310249119748000,
    402496058002498157309224257], tipLo, tipHi⟩

private theorem tipOk : tipFace.matchesGrid trio 3982039 = true := by decide +kernel

private theorem tipBound : tip trio 80 108 (price 3982039) := by
  unfold tip
  refine Face.segment tipFace trio 3982039 tipOk (g:=fun t ↦ shade (t/((80:ℝ)/(108:ℕ))^2))
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (certified tipLoProof0) (certified tipHiProof0)
  intro t
  norm_num [tipFace,eval,shade,eye,Finset.sum_range_succ,Nat.factorial]
  ring

private theorem capBound : cap trio 80 108 (price 3982039) := by
  intro t h
  norm_num [Set.mem_Icc] at h

theorem interior : ∀ x ∈ Icc (80:ℝ) 108, Approx tab 80 x (price 3982039) :=
  compact approved (tally.size.trans (by norm_num [fee])) measured (by norm_num) tipBound capBound

end
end Ruler170.FinitePoly.LegG80c
#check @Ruler170.FinitePoly.LegG80c.interior
#print axioms Ruler170.FinitePoly.LegG80c.interior
