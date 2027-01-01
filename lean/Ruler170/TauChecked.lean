module

public import Ruler170.TauClosed
public import Ruler170.TapFive

/-! Pago del radio en la escala 2^60 y exclusión de la marca de fallo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

open Panels.Cubic (Chunk wide)
open Ruler170.Gram.Digits

/-- Una entrada que no supera la prueba de radio no cabe en la palabra. -/
def entry (n : ℕ) : ℤ :=
  let v := closed n
  if v.rad ≤ 10^15 then 2^60*v.mid/base else 2^70

theorem rounded {v : Ball} {z : ℝ} (e : Enc v z) (r : v.rad ≤ 10^15) :
    |2^60*z - ((2^60*v.mid/base:ℤ):ℝ)| ≤ 12000000 := by
  have E := abs_le.mp e
  have R : (v.rad : ℝ) ≤ 10^15 := by exact_mod_cast r
  have F := abs_le.mp (Jets.floor_cost (2^60*v.mid) base base_pos)
  norm_num [base] at E F ⊢
  rw [abs_le]
  constructor <;> linarith only [E.1,E.2,F.1,F.2,R]

theorem entry_ok (d : Cell) (h : |entry d.val| ≤ 2^69) :
    |2^60*profileTau 0.6219 d - (entry d.val:ℝ)| ≤ 42000000 := by
  have a := tauFive_error d
  rw [← closedTau_eq] at a
  unfold entry at h ⊢
  dsimp only at h ⊢
  split
  · rename_i r
    exact (abs_sub_le _ (2^60*closedTau d) _).trans
      ((add_le_add a (rounded (closed_ok d) r)).trans (by norm_num))
  rename_i n
  rw [ite_eq_right n] at h
  norm_num at h

theorem table_ok {u : ℕ} (p : Chunk (2^69) entry 0 1416 u) (d : Cell) :
    IntegerAxes.budget.tau.At 60 (profileTau 0.6219 d)
      ((wide (2^69) 1416 11 u).entry rowBase d.val) := by
  have w := p.word (k := 11) (by decide) (by decide +kernel) (by decide)
  have b := w.bound d.val d.isLt
  have q : |(wide (2^69) 1416 11 u).entry rowBase d.val| ≤ 2^69 := by exact_mod_cast b
  rw [w.read d.val d.isLt] at q ⊢
  exact ⟨(entry_ok d q).trans (by norm_num [IntegerAxes.budget]),q⟩

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @entry_ok
#check @table_ok
#print axioms rounded
#print axioms entry_ok
#print axioms table_ok
