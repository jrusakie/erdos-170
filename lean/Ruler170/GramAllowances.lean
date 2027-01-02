module

public import Ruler170.GramBudget

/-! Dos repartos del mismo error de fila sin calcular entradas de Gram. -/

@[expose] public section
noncomputable section

namespace Ruler170.Wirtinger.Trace.ProfileBudget
open Ruler170.Spectral Ruler170.Gram.Digits

/-- Se conservan las siete hipótesis originales distintas de τ. -/
def wideTau : ProfileBudget :=
  ⟨⟨82231274.2195,2^69⟩,⟨0.51,2^27⟩,⟨0.51,2^30⟩,⟨0.51,2^30⟩,
   ⟨0.51,2^30⟩,⟨0.51,2^30⟩,⟨0.51,2^30⟩,⟨0.51,2^30⟩⟩

/-- La segunda vía requiere certificar tres cotas de tamaño más ajustadas
    en ξ, ζ⁻ y ζ⁺. Las tolerancias incluyen el redondeo final. -/
def shortTap : ProfileBudget :=
  ⟨⟨1330000000,2^69⟩,⟨0.51,2^27⟩,⟨1.50,2^27⟩,⟨0.56,2^26⟩,
   ⟨0.51,2^30⟩,⟨0.60,2^25⟩,⟨0.51,2^30⟩,⟨0.51,2^30⟩⟩

theorem wideTau_fits : wideTau.Fits := by
  norm_num [Fits,total,Allowance.plus,Allowance.times,wideTau]

theorem shortTap_fits : shortTap.Fits := by
  norm_num [Fits,total,Allowance.plus,Allowance.times,shortTap]

theorem shortTap_total : shortTap.total.error = 4560956259.1568 := by
  norm_num [total,Allowance.plus,Allowance.times,shortTap]

theorem wideTau_error {A : Plan} {a r : ℝ} {T : UpperTables}
    (h : Budgeted wideTau A a r T) (i j : Cell) (e : i ≤ j) :
    |2^60 * A.sign a r i j - (T.matrix i j : ℝ)| ≤ 4600000000 :=
  (h.entry e).error.trans wideTau_fits.1

theorem shortTap_error {A : Plan} {a r : ℝ} {T : UpperTables}
    (h : Budgeted shortTap A a r T) (i j : Cell) (e : i ≤ j) :
    |2^60 * A.sign a r i j - (T.matrix i j : ℝ)| ≤ 4560956259.1568 :=
  (h.entry e).error.trans shortTap_total.le

end Ruler170.Wirtinger.Trace.ProfileBudget
open Ruler170.Wirtinger.Trace.ProfileBudget
#check @wideTau_error
#check @shortTap_error
#print axioms wideTau_fits
#print axioms shortTap_fits
#print axioms wideTau_error
#print axioms shortTap_error
