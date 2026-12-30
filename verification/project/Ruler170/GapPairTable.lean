module

public import Ruler170.GapFour

/-! Mezclas afines de dos perfiles tabulados en cada uno de los dos argumentos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

open Stationary Stationary.Solution Enclose

def cross4 (r s a b c d : ℝ) := a + s*b + r*c + r*s*d

theorem corr_expansion {b : ℝ} {f g j l : ℝ → ℝ} (p : Piece b f) (q : Piece b g)
    (u : Piece b j) (v : Piece b l) (r s t : ℝ) :
    Stationary.corr (f + r • g) (j + s • l) t =
      cross4 r s (Stationary.corr f j t) (Stationary.corr f l t)
        (Stationary.corr g j t) (Stationary.corr g l t) := by
  have E := p.product u.integrable t
  have F := (p.product v.integrable t).const_mul s
  have J := (q.product u.integrable t).const_mul r
  have L := (q.product v.integrable t).const_mul (r*s)
  have EF : Integrable fun x ↦ f x * j (x+t) + s*(f x*l (x+t)) := E.add F
  have EFJ : Integrable fun x ↦ f x * j (x+t) + s*(f x*l (x+t)) + r*(g x*j (x+t)) := EF.add J
  unfold Stationary.corr cross4
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add E F,← integral_add EF J,← integral_add EFJ L]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

theorem cross4_error {r s a b c d A B C D : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (a' : |a-A| ≤ 2e-12) (b' : |b-B| ≤ 2e-12) (c' : |c-C| ≤ 2e-12)
    (d' : |d-D| ≤ 2e-12) :
    |cross4 r s a b c d - cross4 r s A B C D| ≤ 8e-12 := by
  have v {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 2e-12) : |x*y| ≤ 2e-12 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) a).trans b
  rw [cross4,cross4,abs_le]
  constructor <;> linarith only [abs_le.mp a',abs_le.mp (v hs b'),
    abs_le.mp (v hr c'),abs_le.mp (v hr (v hs d'))]

def paired (F G J L : Data) (r s t : ℝ) :=
  cross4 r s (approx true F J (1+t)) (approx true F L (1+t))
    (approx true G J (1+t)) (approx true G L (1+t))

theorem pair_table {b r s t : ℝ} {f g j l : ℝ → ℝ} {F G J L : Data}
    (p : Entry b f F) (q : Entry b g G) (u : Entry b j J) (v : Entry b l L)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (ht : t ≤ 1) :
    |Stationary.corr (f + r • g) (j + s • l) t - paired F G J L r s t| ≤ 8e-12 := by
  rw [corr_expansion p.actual q.actual u.actual v.actual,paired]
  exact cross4_error hr hs (p.corr u ht) (p.corr v ht) (q.corr u ht) (q.corr v ht)

def headPlus (β : ℝ) := paired dual yData forward slope (-β) β
def headMinus (β : ℝ) := paired forward slope dual yData β (-β)

theorem forward_table {β t : ℝ} (hβ : |β| ≤ 1) (ht : t ∈ Icc (0:ℝ) 0.271) :
    |fixedD β t - headPlus β t| ≤ 8e-12 := by
  have E := verified_residuals.narrow.toTables
  obtain ⟨a,b,h,w,S⟩ := E.arc.solve
  obtain ⟨g,P⟩ := (E.variation S.1).exists
  rw [D_front S P β ht,sub_eq_add_neg w,← neg_smul]
  exact pair_table (dual_entry S) (response_entry S P) (primal_entry S) (slope_entry S P)
    (by rwa [abs_neg]) hβ (ht.2.trans (by norm_num))

theorem backward_table {a b : ℝ} {h w g : ℝ → ℝ} (S : Solution a b h w)
    (P : Variation a b h g) {β t : ℝ} (hβ : |β| ≤ 1) (ht : t ≤ 1) :
    |Stationary.corr (h + β • g) (w - β • Yinside S P) t - headMinus β t| ≤ 8e-12 := by
  rw [sub_eq_add_neg w,← neg_smul]
  exact pair_table (primal_entry S) (slope_entry S P) (dual_entry S) (response_entry S P)
    hβ (by rwa [abs_neg]) ht

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.corr_expansion
#check @Gap.pair_table
#check @Gap.forward_table
#check @Gap.backward_table
#print axioms Gap.corr_expansion
#print axioms Gap.pair_table
#print axioms Gap.forward_table
#print axioms Gap.backward_table
