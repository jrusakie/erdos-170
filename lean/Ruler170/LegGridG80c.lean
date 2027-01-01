module

public import Ruler170.LegTrioG80c

/-! Verificación espectral de la fila G80c del apéndice E. Véase filter_strip.py. -/

@[expose] public section
open Set
namespace Ruler170.FinitePoly.LegG80c
open Strip
noncomputable section

private theorem batcha0 : slice tab 108 0 0 trio.a 0 1 = true := by decide +kernel
private theorem batcha1 : slice tab 108 0 0 trio.a 1 12 = true := by decide +kernel
private theorem batcha13 : slice tab 108 0 0 trio.a 13 12 = true := by decide +kernel
private theorem batcha25 : slice tab 108 0 0 trio.a 25 12 = true := by decide +kernel
private theorem batcha37 : slice tab 108 0 0 trio.a 37 12 = true := by decide +kernel
private theorem batcha49 : slice tab 108 0 0 trio.a 49 12 = true := by decide +kernel
private theorem batcha61 : slice tab 108 0 0 trio.a 61 12 = true := by decide +kernel
private theorem batcha73 : slice tab 108 0 0 trio.a 73 12 = true := by decide +kernel
private theorem batcha85 : slice tab 108 0 0 trio.a 85 12 = true := by decide +kernel
private theorem batcha97 : slice tab 108 0 0 trio.a 97 12 = true := by decide +kernel
private theorem batcha109 : slice tab 108 0 0 trio.a 109 12 = true := by decide +kernel
private theorem batcha121 : slice tab 108 0 0 trio.a 121 12 = true := by decide +kernel
private theorem batcha133 : slice tab 108 0 0 trio.a 133 12 = true := by decide +kernel
private theorem batcha145 : slice tab 108 0 0 trio.a 145 12 = true := by decide +kernel

private theorem measureda : calibrated tab 108 0 0 trio.a = true := by
  apply pieces (by decide +kernel)
  apply joined (by decide +kernel) batcha0
  apply joined (by decide +kernel) batcha1
  apply joined (by decide +kernel) batcha13
  apply joined (by decide +kernel) batcha25
  apply joined (by decide +kernel) batcha37
  apply joined (by decide +kernel) batcha49
  apply joined (by decide +kernel) batcha61
  apply joined (by decide +kernel) batcha73
  apply joined (by decide +kernel) batcha85
  apply joined (by decide +kernel) batcha97
  apply joined (by decide +kernel) batcha109
  apply joined (by decide +kernel) batcha121
  apply joined (by decide +kernel) batcha133
  apply joined (by decide +kernel) batcha145
  decide +kernel

private theorem batchb0 : slice tab 108 1 1 trio.b 0 1 = true := by decide +kernel
private theorem batchb1 : slice tab 108 1 1 trio.b 1 12 = true := by decide +kernel
private theorem batchb13 : slice tab 108 1 1 trio.b 13 12 = true := by decide +kernel
private theorem batchb25 : slice tab 108 1 1 trio.b 25 12 = true := by decide +kernel
private theorem batchb37 : slice tab 108 1 1 trio.b 37 12 = true := by decide +kernel
private theorem batchb49 : slice tab 108 1 1 trio.b 49 12 = true := by decide +kernel
private theorem batchb61 : slice tab 108 1 1 trio.b 61 12 = true := by decide +kernel
private theorem batchb73 : slice tab 108 1 1 trio.b 73 12 = true := by decide +kernel
private theorem batchb85 : slice tab 108 1 1 trio.b 85 12 = true := by decide +kernel
private theorem batchb97 : slice tab 108 1 1 trio.b 97 12 = true := by decide +kernel
private theorem batchb109 : slice tab 108 1 1 trio.b 109 12 = true := by decide +kernel
private theorem batchb121 : slice tab 108 1 1 trio.b 121 12 = true := by decide +kernel
private theorem batchb133 : slice tab 108 1 1 trio.b 133 12 = true := by decide +kernel

private theorem measuredb : calibrated tab 108 1 1 trio.b = true := by
  apply pieces (by decide +kernel)
  apply joined (by decide +kernel) batchb0
  apply joined (by decide +kernel) batchb1
  apply joined (by decide +kernel) batchb13
  apply joined (by decide +kernel) batchb25
  apply joined (by decide +kernel) batchb37
  apply joined (by decide +kernel) batchb49
  apply joined (by decide +kernel) batchb61
  apply joined (by decide +kernel) batchb73
  apply joined (by decide +kernel) batchb85
  apply joined (by decide +kernel) batchb97
  apply joined (by decide +kernel) batchb109
  apply joined (by decide +kernel) batchb121
  apply joined (by decide +kernel) batchb133
  apply joined (by decide +kernel) finalBlock
  decide +kernel

private theorem batchc0 : slice tab 108 0 2 trio.c 0 1 = true := by decide +kernel
private theorem batchc1 : slice tab 108 0 2 trio.c 1 12 = true := by decide +kernel
private theorem batchc13 : slice tab 108 0 2 trio.c 13 12 = true := by decide +kernel
private theorem batchc25 : slice tab 108 0 2 trio.c 25 12 = true := by decide +kernel
private theorem batchc37 : slice tab 108 0 2 trio.c 37 12 = true := by decide +kernel
private theorem batchc49 : slice tab 108 0 2 trio.c 49 12 = true := by decide +kernel
private theorem batchc61 : slice tab 108 0 2 trio.c 61 12 = true := by decide +kernel
private theorem batchc73 : slice tab 108 0 2 trio.c 73 12 = true := by decide +kernel
private theorem batchc85 : slice tab 108 0 2 trio.c 85 12 = true := by decide +kernel
private theorem batchc97 : slice tab 108 0 2 trio.c 97 12 = true := by decide +kernel
private theorem batchc109 : slice tab 108 0 2 trio.c 109 12 = true := by decide +kernel
private theorem batchc121 : slice tab 108 0 2 trio.c 121 12 = true := by decide +kernel
private theorem batchc133 : slice tab 108 0 2 trio.c 133 12 = true := by decide +kernel
private theorem batchc145 : slice tab 108 0 2 trio.c 145 12 = true := by decide +kernel

private theorem measuredc : calibrated tab 108 0 2 trio.c = true := by
  apply pieces (by decide +kernel)
  apply joined (by decide +kernel) batchc0
  apply joined (by decide +kernel) batchc1
  apply joined (by decide +kernel) batchc13
  apply joined (by decide +kernel) batchc25
  apply joined (by decide +kernel) batchc37
  apply joined (by decide +kernel) batchc49
  apply joined (by decide +kernel) batchc61
  apply joined (by decide +kernel) batchc73
  apply joined (by decide +kernel) batchc85
  apply joined (by decide +kernel) batchc97
  apply joined (by decide +kernel) batchc109
  apply joined (by decide +kernel) batchc121
  apply joined (by decide +kernel) batchc133
  apply joined (by decide +kernel) batchc145
  decide +kernel

theorem measured : trio.valid tab 108 = true := by
  rw [Trio.valid,measureda,measuredb,measuredc]
  rfl

end
end Ruler170.FinitePoly.LegG80c
#check @Ruler170.FinitePoly.LegG80c.measured
#print axioms Ruler170.FinitePoly.LegG80c.measured
