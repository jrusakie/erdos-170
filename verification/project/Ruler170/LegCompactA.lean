module

public import Ruler170.StripCompact
public import Ruler170.LegTrioA
public import Ruler170.LegTipLoA
public import Ruler170.LegTipHiA
public import Ruler170.LegCapLoA
public import Ruler170.LegCapHiA

/-! Verificación espectral de la fila A del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegA
open Strip
noncomputable section

open Ruler170.Enclose

def tipFace : Face := ⟨456115929425514047601250939663723965861666538535250,
    [-311983295727051608559255642729987192649379912358111,
    1929181382305151784390010612929548038414775598000000,
    -2719879286332909218209403302669457199412592000000000,
    1533861647240936108703503343843476348467200000000000,
    -463399941923937881555851359665681817600000000000000,
    87110654974340610788156098331934720000000000000000,
    -11164908327381135428398041006080000000000000000000,
    1037866722214286462151557120000000000000000000000], tipLo, tipHi⟩

private theorem tipOk : tipFace.matchesGrid trio 1995040850 = true := by decide +kernel

private theorem tipBound : tip trio 13.27 28 (price 1995040850) := by
  unfold tip
  refine Face.segment tipFace trio 1995040850 tipOk (g:=fun t ↦ shade (t/((13.27:ℝ)/(28:ℕ))^2))
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (onRange.join (certified tipLoProof0) (certified tipLoProof1)) (onRange.join (certified tipHiProof0) (certified tipHiProof1))
  intro t
  norm_num [tipFace,eval,shade,eye,Finset.sum_range_succ,Nat.factorial]
  ring

def capFace : Face := ⟨250,
    [79], capLo, capHi⟩

private theorem capOk : capFace.matchesGrid trio 1995040850 = true := by decide +kernel

private theorem capBound : cap trio 13.27 28 (price 1995040850) := by
  unfold cap
  refine Face.segment capFace trio 1995040850 capOk (g:=fun t ↦ 0.316)
    (by norm_num [End.point]) (by norm_num [End.point,min_def]) ?_
    (certified capLoProof0) (certified capHiProof0)
  intro t
  norm_num [capFace,eval]

theorem interior : ∀ x ∈ Icc (13.27:ℝ) 28, Approx tab 13.27 x (price 1995040850) :=
  compact approved (tally.size.trans (by norm_num [fee])) measured (by norm_num) tipBound capBound

end
end Ruler170.FinitePoly.LegA
#check @Ruler170.FinitePoly.LegA.interior
#print axioms Ruler170.FinitePoly.LegA.interior
