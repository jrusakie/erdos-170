module

public import Ruler170.JetTangent
public import Ruler170.JetVNeg
public import Ruler170.JetVPos
public import Ruler170.JetVEnd
public import Ruler170.JetPPos
public import Ruler170.ResponseInput

/-! La ecuación de respuesta en una sola lista de impulsos, antes del cálculo de extremos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary
noncomputable section

theorem y_good : Good yData := ⟨y_ok,by decide,y_height⟩

def yCaps : Caps := ⟨5*10^180-10^130,5*10^180-10^130,2*10^166-10^130⟩

def responseTrack (neg pos last : Train) : Track :=
  (((pairTrack neg hPos).plus (((pairTrack pos hPos).cut B).right B)).plus
   ((pairTrack (scale (-1) vNeg) pPos).plus
    (((pairTrack (scale (-1) vPos) pPos).cut B).right B))).plus
   (Track.start (shift B (scale cA last) ++ shift B (scale (-1) (scale S vEnd))))

def responseCode := responseTrack (source yData true false)
  (source yData false false) (source yData false true)

theorem evalT_negative (u : Train) (s : ℤ) (x : ℝ) :
    evalT (scale (-1) u) s x = -evalT u s x := by
  simp only [evalT,read_scale,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div]

theorem evalT_negative_mix (u v : Train) (s : ℤ) (x : ℝ) :
    evalT (mix (scale (-1) u) v) s x = -evalT (mix u v) s x := by
  rw [evalT,← train_conv,evalT,← train_conv]
  simp only [conv,read_scale,Int.cast_neg,Int.cast_one,one_mul,neg_mul,integral_neg,neg_div]

/-- La correlación refleja el primer argumento. Solo se corta la parte ordinaria. -/
def sumTerms (f g : Data) (t : ℝ) :=
  evalT (mix (source f true false) (source g false false)) (S*S) (1+t) +
  evalT (mix (source f false false) (source g false false)) (S*S) t

theorem sumTerms_close {f g : Data} (F : Good f) (G : Good g)
    (p : Piece b₀ f.val) (q : Integrable g.val) {t : ℝ} (h : t ≤ 1) :
    |sumTerms f g t - symm f.val g.val t| ≤ 6e-69 := by
  have K : Integrable (fun x ↦ f.val x * g.val (t-x)) :=
    (near F false).integrable (near G false) (by linarith only [h] : t ≤ 2)
  have e : symm f.val g.val t = conv f.val g.val t + corr f.val g.val t := by
    unfold Stationary.symm
    simp_rw [mul_add,add_comm t]
    exact integral_add K (p.product q t)
  rw [e,add_comm (conv _ _ _),sumTerms,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (corr_close F G h) (ordinary_close F G h)).trans
    (by norm_num))

theorem response_eval {t : ℝ} (h : t ≤ 1) :
    evalT responseCode.seq (S*S) (1+t) =
      sumTerms yData forward t - sumTerms dual slope t +
      (a₀*evalT (source yData false true) S t - evalT (source dual false true) S t) := by
  change evalT (((mix (source yData true false) hPos ++
    shift B (crop B (mix (source yData false false) hPos))) ++
    (mix (scale (-1) vNeg) pPos ++ shift B (crop B (mix (scale (-1) vPos) pPos)))) ++
    (shift B (scale cA (source yData false true)) ++ shift B (scale (-1) (scale S vEnd))))
    (S*S) (1+t) = _
  rw [evalT_add,evalT_add,evalT_add,evalT_add,evalT_add,evalT_cropped _ _ h,evalT_cropped _ _ h,
    evalT_slide,evalT_slide,evalT_negative,evalT_negative_mix,evalT_negative_mix,evalT_cA,
    evalT_scale_S,sumTerms,sumTerms,hPos_eq,vPos_eq,vNeg_eq,pPos_eq,vEnd_eq]
  ring

end
end Ruler170.Jets
open Ruler170.Jets
#check @response_eval
#print axioms y_good
#print axioms sumTerms_close
#print axioms response_eval
