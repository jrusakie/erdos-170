module

public import Ruler170.JointCell

/-! Suma de los incrementos de los paneles y cancelación de trazas consecutivas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Passage
variable (w : Passage) {p : Panel} {y a b : ℝ} {us : List Panel} {n : ℕ}

def original (d : ℤ) (us : List Panel) (y x : ℝ) :=
  pieces (poly d) us (w.input x y) * w.coeff x y

def density (d : ℤ) (us : List Panel) (y x : ℝ) :=
  pieces (rise d) us (w.input x y) * w.speed * w.coeff x y +
    pieces (poly d) us (w.input x y) * w.rateW x y

def meter (d : ℤ) (a b y : ℝ) (n : ℕ) :=
  hit a b (w.mark n y) * w.speed * w.coeff (w.mark n y) y / (d:ℝ)

def events (d e : ℤ) (us : List Panel) (a b y : ℝ) :=
  ((nodes e us).map (fun u ↦ (u.2:ℝ)*w.meter d a b y u.1)).sum

theorem original_cons (d : ℤ) (p : Panel) (us : List Panel) (y x : ℝ) :
    w.original d (p::us) y x =
      (w.cell p y).indicator (w.smooth d p y) x + w.original d us y x := by
  by_cases e : w.input x y ∈ domain p <;>
    simp only [original,pieces_cons,cell,indicator,mem_ofPred_eq,smooth,e,ite_false,ite_true] <;> ring

theorem density_cons (d : ℤ) (p : Panel) (us : List Panel) (y : ℝ) :
    w.density d (p::us) y =
      (w.cell p y).indicator (w.flux d p y) + w.density d us y := by
  funext x
  simp only [density,pieces_cons,cell,Pi.add_apply,indicator,mem_ofPred_eq,flux]
  split <;> ring

theorem density_int (d : ℤ) (us : List Panel) (y a b : ℝ) :
    IntegrableOn (w.density d us y) (Ioc a b) := by
  induction us with
  | nil =>
    rw [show w.density d [] y = fun _ ↦ 0 by funext x; simp [density,pieces] ]
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  | cons p us ih =>
    rw [w.density_cons]
    exact (w.cell_int (w.flux_cont d p y) p a b y).add ih

theorem panel_step (d : ℤ) (v : p.valid = true) (h : a ≤ b)
    (l : ∀ i, a ≠ w.mark i y) (r : ∀ i, b ≠ w.mark i y) :
    (w.cell p y).indicator (w.smooth d p y) b - (w.cell p y).indicator (w.smooth d p y) a =
    (∫ x in Ioc a b, (w.cell p y).indicator (w.flux d p y) x) +
      (leftValue p.z:ℝ) * w.meter d a b y p.l - (p.z.sum:ℝ) * w.meter d a b y p.r := by
  rw [w.cell_increment v (w.flux_cont d p y) (w.smooth_D d p y) h l r]
  simp only [meter,smooth,input_mark,left_poly v,right_poly v]
  ring

theorem chain_step (d e : ℤ) (v : chain n us = true) (h : a ≤ b)
    (l : ∀ i, a ≠ w.mark i y) (r : ∀ i, b ≠ w.mark i y) :
    w.original d us y b - w.original d us y a =
    (∫ x in Ioc a b, w.density d us y x) +
      (e:ℝ) * w.meter d a b y n + w.events d e us a b y := by
  induction us generalizing n e with
  | nil =>
    have : n = B := of_decide_eq_true v
    subst n
    simp [original,density,pieces,events,nodes]
  | cons p us ih =>
    obtain ⟨rfl,s,t⟩ := Chain.cons v
    have H := ih p.z.sum t
    have E : w.events d e (p::us) a b y =
        ((leftValue p.z:ℝ)-e)*w.meter d a b y p.l + w.events d p.z.sum us a b y := by
      simp only [events,nodes,List.map_cons,List.sum_cons,Int.cast_sub]
    rw [w.original_cons,w.original_cons,w.density_cons,E]
    simp only [Pi.add_apply,integral_add (w.cell_int (w.flux_cont d p y) p a b y)
      (w.density_int d us y a b)]
    linarith only [w.panel_step d s h l r,H]

theorem increments (T : Table) (v : chain knot T.rows = true) (h : a ≤ b) :
    ∀ᵐ y ∂volume.restrict mesh, w.original T.den T.rows y b - w.original T.den T.rows y a =
      (∫ x in Ioc a b, w.density T.den T.rows y x) + w.events T.den 0 T.rows a b y := by
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr (w.mark_away a)),
    ae_restrict_of_ae (ae_all_iff.mpr (w.mark_away b))] with y l r
  simpa only [Int.cast_zero,zero_mul,add_zero] using w.chain_step T.den 0 v h l r

end Passage

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Passage.density_int
#check @Passage.chain_step
#check @Passage.increments
#print axioms Passage.density_int
#print axioms Passage.chain_step
#print axioms Passage.increments
