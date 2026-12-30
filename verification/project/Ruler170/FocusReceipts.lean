module

public import Ruler170.FocusSized

/-! Lectura de las ocho filas terminales. La única convención sobre
los extremos es la de FocusPartition. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Localization.Drift Windows Reduction

def Proves (μ : Measure ℝ) (o : Claim) (z : ℤ) := (z:ℝ) ≤ o.value μ

def Row.cert (A : Atlas) (s : Ledger) (o : Claim) (z : ℤ) (f : Row) :=
  f.test A s o && decide (z ≤ f.bid A s)

structure Receipt where
  p : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  lo : ℤ
  hi : ℤ
  cut : ℤ
  sq : ℤ
  bottom : ℤ
  top : ℤ
  mid : ℤ
  last : ℤ

namespace Receipt

structure Earned (μ : Measure ℝ) (d : Receipt) : Prop where
  low : Proves μ (.win (.low 200)) d.lo
  high : Proves μ (.win (.up 0 640)) d.hi
  gap : Proves μ (.win (.up 200 720)) d.cut
  spread : Proves μ (.spread d.p) d.sq
  bottom : Proves μ (.stairs 720 640 R (-d.a)) d.bottom
  top : Proves μ (.stairs 720 640 (-R) d.a) d.top
  mid : Proves μ (.stairs 800 640 (-R) d.b) d.mid
  last : Proves μ (.stairs 880 640 (-R) d.c) d.last

variable {μ : Measure ℝ}

theorem certify [IsFiniteMeasure μ] {A : Atlas} {s : Ledger} {o : Claim} {z : ℤ} {f : Row}
    (h : Sized μ) (k : Valid μ A) (v : Holds μ s) (b : f.cert A s o z = true) :
    Proves μ o z := by
  rw [Row.cert,Bool.and_eq_true,decide_eq_true_eq] at b
  exact le_trans (by exact_mod_cast b.2 : (z:ℝ) ≤ (f.bid A s:ℝ)) (Row.sound h k v b.1)

theorem low_bound {x : ℤ} (h : Proves μ (.win (.low 200)) x) :
    (x:ℝ) ≤ initial μ*R := by
  have a : prefixSet true 200 = Ico 0 (1/20:ℝ) := by norm_num [prefixSet,closedAt,edge]
  simpa only [Proves,Claim.value,Claim.linear,Claim.cuts,Claim.adjust,Win.value,a,
    zero_add,add_zero,initial] using h

theorem high_bound {x : ℤ} (h : Proves μ (.win (.up 0 640)) x) :
    (x:ℝ) ≤ -μ.real (prefixSet true 640)*R := by
  simpa only [Proves,Claim.value,Claim.linear,Claim.cuts,Claim.adjust,Win.value,
    strip,prefix_zero,sdiff_empty,zero_add,add_zero] using h

theorem gap_bound {x : ℤ} (h : Proves μ (.win (.up 200 720)) x) :
    (x:ℝ) ≤ -μ.real (Icc 0.05 0.18)*R := by
  have a : strip true 200 720 = Icc 0.05 0.18 := by
    ext x
    norm_num [strip,prefixSet,closedAt,edge]
    constructor
    · rintro ⟨⟨t,z⟩,s⟩
      exact ⟨by linarith only [s t],z⟩
    rintro ⟨t,z⟩
    exact ⟨⟨by linarith,z⟩,fun _ ↦ by linarith⟩
  simpa only [Proves,Claim.value,Claim.linear,Claim.cuts,Claim.adjust,Win.value,a,
    zero_add,add_zero] using h

theorem spread_bound {p x : ℤ} (h : Proves μ (.spread p) x) :
    (x:ℝ) ≤ -(R:ℝ)*second μ (Focus.centre p) := by
  simpa only [Proves,Claim.value,Claim.linear,Claim.cuts,Claim.adjust,zero_add,R,
    Int.cast_natCast] using h

theorem stairs_bound {i : ℕ} {a b x : ℤ} (h : Proves μ (.stairs i 640 a b) x) :
    (x:ℝ) ≤ μ.real (prefixSet true i)*a + μ.real (prefixSet true 640)*b := by
  simpa only [Proves,Claim.value,Claim.linear,Claim.cuts,Claim.adjust,zero_add,add_zero] using h

theorem outer (μ : Measure ℝ) [IsFiniteMeasure μ] {i : ℕ} {z : ℝ} (t : 0.18 ≤ z)
    (h : prefixSet true i = Icc 0 z) :
    μ.real (prefixSet true i) = μ.real (Icc 0 0.18) + μ.real (Ioc 0.18 z) := by
  have k : Disjoint (Icc (0:ℝ) 0.18) (Ioc 0.18 z) :=
    disjoint_left.mpr fun _ l r ↦ r.1.not_ge l.2
  rw [h,← measureReal_union k measurableSet_Ioc,Icc_union_Ioc_eq_Icc (by norm_num) t]

end Receipt
end Ruler170.Focus
open Ruler170.Focus.Receipt
#print axioms certify
#print axioms gap_bound
#print axioms outer
