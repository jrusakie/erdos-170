module

public import Ruler170.JointIncrement

/-! Construcción de los datos de derivación en las dos esquinas con las tres listas y el par. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


open IntegerAxes

theorem jump_list (js : List Jump) (G : Jump → ℝ) :
    (∑ i : Fin js.length, G (js.get i)) = (js.map G).sum := by
  conv_rhs => rw [← List.ofFn_get js,List.map_ofFn,List.sum_ofFn]
  rfl

def pairJumps := [Pair.jump (-b₀) (factor * (-(Pair.val b₀/2))),
  Pair.jump b₀ (factor * (Pair.val b₀/2))]

theorem pairJumps_price : (pairJumps.map Jump.cap).sum = factor * Pair.val b₀ := by
  have P := factor_pos
  have V : 0 < Pair.val b₀ := exp_pos _
  change |factor * (-(Pair.val b₀/2))| + (|factor * (Pair.val b₀/2)| + 0) = _
  rw [mul_neg,abs_neg,abs_of_pos (by positivity : 0 < factor * (Pair.val b₀/2))]
  ring

theorem jump_times (z t a b y : ℝ) :
    (Pair.jump z (factor*t)).stepOn a b y = factor * (Pair.jump z t).stepOn a b y := by
  rw [Pair.jump_step,Pair.jump_step]
  split <;> simp only [mul_zero]

theorem pair_change {a b : ℝ} (p : a ∈ mesh) (q : b ∈ mesh) (h : a ≤ b) :
    ∀ᵐ y ∂volume.restrict mesh,
      factor * (pairKernel b₀).val b y - factor * (pairKernel b₀).val a y =
      change (Pair.slope.scale factor) a b y + crosses pairJumps a b y := by
  filter_upwards [Pair.jet.identity a p b q h] with y H
  rw [← mul_sub,H,scale_change,crosses,pairJumps,List.map_cons,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_cons,List.sum_nil,add_zero,jump_times,jump_times]
  change factor * (change Pair.slope a b y + ∑ i : Fin 2, (![Pair.minusLine, Pair.plusLine] i).stepOn a b y) =
    factor * change Pair.slope a b y + (factor * Pair.minusLine.stepOn a b y + factor * Pair.plusLine.stepOn a b y)
  rw [Fin.sum_univ_two,mul_add,mul_add]
  rfl

def allJumps (r : ℤ) := rowJumps (phi r) ++ Passage.total.jumps (eta r) ++ pairJumps

variable {r : ℤ} {j k u j' k' u' : ℝ}

def fullJet (p : (phi r).Checked base j k B u) (q : (eta r).Checked 0 j' k' knot u') :
    Jet ((plan chosenTable).kernel 0.6219 (r/10000)) where
  regular := regular p.lag q.anti
  count := (allJumps r).length
  jump := (allJumps r).get
  identity a l b t h := by
    filter_upwards [p.lag_increment l t h,q.anti_increment l t h,pair_change l t h,
      ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc)] with y L R C s
    rw [Plan.val _ _ _ t s,Plan.val _ _ _ l s,Plan.raw,Plan.raw,lag_row p.ok,
      lag_row p.ok,line_column,line_column,regular,add_change,add_change,
      jump_list (allJumps r) (fun J ↦ J.stepOn a b y)]
    change _ = _ + crosses (allJumps r) a b y
    rw [allJumps,crosses_append,crosses_append]
    unfold factor at *
    linarith only [L,R,C]

theorem fullJet_height (p : (phi r).Checked base j k B u)
    (q : (eta r).Checked 0 j' k' knot u') :
    (fullJet p q).height ≤ 2*0.907*u + 2.54*u' + 0.586 := by
  change (∑ i : Fin (allJumps r).length, ((allJumps r).get i).cap) ≤ _
  rw [jump_list (allJumps r) Jump.cap]
  simp only [allJumps,rowJumps,List.map_append,List.sum_append,pairJumps_price,
    Passage.price_eq _ (phi r) p.pos,Passage.price_eq _ (eta r) q.pos,Passage.price,Passage.free]
  linarith only [p.cost,q.cost,pair_price]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @pair_change
#check @fullJet
#check @fullJet_height
#print axioms pair_change
#print axioms fullJet
#print axioms fullJet_height
