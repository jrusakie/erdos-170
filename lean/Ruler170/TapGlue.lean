module

public import Ruler170.TapTower
public import Ruler170.JointEnergy

/-! Empalme de la torre en todos los nudos y prolongación a la derecha. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

/-- La última carta integra el polinomio cero a partir de 1. -/
def tip : Panel := ⟨B,3*B,[]⟩

theorem tip_ok : tip.valid = true := by decide +kernel

def through (d : ℤ) (e : Tower ℤ) : List Panel → ℝ → Tower ℝ
  | [], x => chart d tip (grow tip e) x
  | p::ps, x => if x ≤ Enclose.edge p.r then chart d p (grow p e) x
    else through d (finish (grow p e)) ps x

variable {i : ℕ} {p : Panel} {ps : List Panel} {a b : ℝ}

theorem first_edge (h : chain i ps = true) (d : ℤ) (e : Tower ℤ) :
    through d e ps (Enclose.edge i) = state d e := by
  cases ps with
  | nil =>
    have H : i = B := of_decide_eq_true h
    rw [H,through]
    exact chart_left tip_ok d e
  | cons p ps =>
    obtain ⟨rfl,v,_⟩ := Chain.cons h
    rw [through,ite_eq_left (edge_le.mpr (Enclose.valid p v).le),chart_left v]

theorem through_tail (v : p.valid = true) (h : chain p.r ps = true)
    (d : ℤ) (e : Tower ℤ) {x : ℝ} (t : Enclose.edge p.r ≤ x) :
    through d e (p::ps) x = through d (finish (grow p e)) ps x := by
  rcases t.eq_or_lt with rfl|u
  · rw [through,ite_eq_left le_rfl,chart_right v,first_edge h]
  rw [through,ite_eq_right u.not_ge]

theorem strips (d : ℤ) (ps : List Panel) (s r a b : ℝ) :
    IntegrableOn (strip (pieces (poly d) ps) s r) (Ioc a b) := by
  induction ps with
  | nil =>
    have E : strip (pieces (poly d) []) s r = 0 := by
      funext x
      simp [strip,pieces]
    rw [E]
    exact integrableOn_zero
  | cons p ps ih =>
    have E : strip (pieces (poly d) (p::ps)) s r =
        (domain p).indicator (strip (poly d p) s r) + strip (pieces (poly d) ps) s r := by
      funext x
      simp only [strip,pieces_cons,Pi.add_apply,add_mul]
      by_cases m : x ∈ domain p
      · rw [indicator_of_mem m,indicator_of_mem m,strip]
      rw [indicator_of_notMem m,indicator_of_notMem m,zero_mul]
    rw [E]
    have C : Continuous (strip (poly d p) s r) :=
      (poly_cont d p).mul (Cubic.cont.comp (show Continuous (linear s r) by
        unfold linear; fun_prop))
    have M : MeasurableSet (domain p) := by
      unfold domain hull
      split
      · exact measurableSet_Icc
      exact measurableSet_Ico
    exact ((C.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator M).add ih

theorem cut {d : ℤ} {P : ℝ → Tower ℝ} (h : a ≤ b) (t : ℝ)
    (l : ∀ y, a ≤ y → y ≤ t → Across (pieces (poly d) ps) P a y)
    (r : ∀ x, t ≤ x → x ≤ b → Across (pieces (poly d) ps) P x b) :
    Across (pieces (poly d) ps) P a b := by
  rcases le_total b t with H|H
  · exact l b h H
  rcases le_total t a with K|K
  · exact r a K h
  intro s hs u
  have E := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le K).mpr (strips d ps s u _ _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le H).mpr (strips d ps s u _ _))
  rw [intervalIntegral.integral_of_le K,intervalIntegral.integral_of_le H,
    intervalIntegral.integral_of_le h] at E
  rw [← E,l t K le_rfl s hs,r t le_rfl H s hs]
  ring

theorem across_tail (k : chain i ps = true) (d : ℤ) (e : Tower ℤ)
    (l : Enclose.edge i ≤ a) (h : a ≤ b) :
    Across (pieces (poly d) ps) (through d e ps) a b := by
  induction ps generalizing i a e with
  | nil =>
    exact ((chart_smooth tip_ok d e).across h).congr rfl rfl (by
      intro x _
      simp [poly,tip,eval,pieces])
  | cons p ps ih =>
    obtain ⟨rfl,v,w⟩ := Chain.cons k
    apply cut h (Enclose.edge p.r)
    · intro y ay yt
      apply ((chart_smooth v d e).across ay).congr
      · rw [through,ite_eq_left (ay.trans yt)]
      · rw [through,ite_eq_left yt]
      intro x hx
      symm
      apply on_panel _ k List.mem_cons_self
      unfold domain
      split
      · exact ⟨l.trans hx.1.le,hx.2.le.trans yt⟩
      exact ⟨l.trans hx.1.le,hx.2.trans_le yt⟩
    · intro x tx xb
      apply (ih w (finish (grow p e)) tx xb).congr
      · rw [through_tail v w d e tx]
      · rw [through_tail v w d e (tx.trans xb)]
      intro y hy
      have u : y ∉ domain p := fun m ↦ hy.1.not_ge ((Chain.contains m).2.trans tx)
      rw [pieces_cons,indicator_of_notMem u,zero_add]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.first_edge
#check @Cubic.through_tail
#check @Cubic.across_tail
#print axioms Cubic.first_edge
#print axioms Cubic.through_tail
#print axioms Cubic.across_tail
