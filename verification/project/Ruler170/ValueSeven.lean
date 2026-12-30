module

public import Ruler170.ValueUniform

/-! Dominación de las siete tarifas anteriores por un único criterio suficiente para el valor. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Cluster

theorem seven {v : ℝ} (n : 0 ≤ v) (h : v ≤ 0.0000163) :
    0.245 ≤ (row v).m v ∧ (row v).h v ≤ 0.1*v := by
  unfold row
  split_ifs <;>
    norm_num only [Row.m,Row.h,rowA,rowB,rowC,rowG,rowM,rowN,rowU] <;>
    constructor <;> linarith

theorem Bounded.enlarge {k : Tilt} {p : Profiles k} {b c a : ℝ} {m : X}
    (h : Bounded p b m c) (n : 0 ≤ c) (e : c ≤ a) : Bounded p b m a := by
  rcases h with z|⟨F,z,r⟩
  · exact Or.inl z
  exact Or.inr ⟨F,z,r.trans (pow_le_pow_left₀ n e 2)⟩

theorem Lower.reduce {u : Test} {a c l : ℝ} {m : X}
    (h : Lower u a m c) (e : l ≤ c) : Lower u a m l := by
  obtain ⟨P,N,i,j,r,k⟩ := h
  exact ⟨P,N,i,j,r,e.trans k⟩

def flatTarget (v β : ℝ) := 0.245*v - 60*|β| *v + 2.21*β^2

structure FlatTest (u : Front) {k : Tilt} (p : Profiles k) : Prop where
  ell : Bounded p u.b (u.ell k) (0.075*√u.V)
  force : Bounded p u.b (u.force k) 25
  core : ∃ m : X, Bounded p u.b m (4*√u.V) ∧
    Lower u.shape u.A (u.main k - u.β • m) (flatTarget u.V u.β - u.constant k)

variable {u : Front} {k : Tilt} {p : Profiles k}

theorem Certificate.flat (n : 0 < u.V) (h : u.V ≤ 0.0000163) (t : Certificate u p) :
    FlatTest u p := by
  obtain ⟨m,e,f⟩ := t.core
  have E := (checked u.V n.le h).2.1
  have q : √(0.063032 * (row u.V).j u.V) ≤ 0.075 :=
    sqrt_le_iff.mpr ⟨by norm_num,E.trans (by norm_num)⟩
  refine ⟨t.ell.enlarge (ell_pos _) ?_,t.force.enlarge (force_pos _) ?_,m,
    e.enlarge (lin_pos _) ?_,f.reduce (sub_le_sub ?_ le_rfl)⟩
  · rw [ellPrice,ite_eq_right n.ne']
    exact mul_le_mul_of_nonneg_right q (sqrt_nonneg _)
  · rw [forcePrice,ite_eq_right n.ne']
    norm_num
  · exact mul_le_mul_of_nonneg_right (by norm_num : (3.7:ℝ) ≤ 4) (sqrt_nonneg _)
  rw [flatTarget,target,ite_eq_right n.ne']
  linarith only [mul_le_mul_of_nonneg_right (seven n.le h).1 n.le,
    mul_nonneg (abs_nonneg u.β) n.le]

theorem FlatTest.bill {B : Source} (d : Domain B u)
    (n : 0 ≤ u.V) (h : u.V ≤ 0.0000163) (t : FlatTest u p) : Bill u p (0.1*u.V) := by
  obtain ⟨m,e,f⟩ := t.core
  have E := Charge.basic (by positivity) t.ell
  have C := Charge.basic (by positivity) e
  have F := Charge.basic (by norm_num) t.force
  have M := (E.plus (C.mul u.β)).plus (F.mul (u.β^2))
  rw [abs_of_nonneg (sq_nonneg u.β)] at M
  refine ⟨_,_,M,?_⟩
  have eq : u.linear k - (u.ell k + u.β • m + u.β^2 • u.force k) =
      u.main k - u.β • m := by unfold Front.linear; abel
  rw [eq]
  apply f.reduce
  refine sub_le_sub ?_ le_rfl
  have c : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  refine le_trans (add_le_add le_rfl ?_) (flat_price n h c)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [d.budget])

def FlatFamilies (A : Axes) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 0.00001622, ∃ (k : Tilt) (p : Profiles k),
    p.Even ∧ LossCap p v (0.1*v) ∧
    ∀ u, Domain (exactSource A exactPair.2) u → Extended u → u.V = v →
      Windows u p A ∧ FlatTest u p

theorem flat_of_exact {A : Axes} (t : ExactFamilies A) : FlatFamilies A := by
  intro v hv
  have h := hv.2.trans (by norm_num : (0.00001622:ℝ) ≤ 0.0000163)
  obtain ⟨k,p,e,l⟩ := t v ⟨hv.1,h⟩
  refine ⟨k,p,e.1,fun x ↦ (e.2.2 x).trans ?_,?_⟩
  · rw [Smoothed.leakage,ite_eq_right hv.1.ne']
    exact (seven hv.1.le h).2
  intro u d z r
  obtain ⟨w,c⟩ := l u d z.base r
  subst v
  exact ⟨w,c.flat hv.1 h⟩

theorem FlatFamilies.value {A : Axes} (t : FlatFamilies A) : ValueFamilies A := by
  intro v hv
  obtain ⟨k,p,e,c,l⟩ := t v hv
  refine ⟨k,p,_,e,c,?_⟩
  intro u d z r
  obtain ⟨w,f⟩ := l u d z r
  subst v
  exact ⟨w,f.bill d hv.1.le (hv.2.trans (by norm_num))⟩

end Ruler170.Affine
open Ruler170.Affine
#check @seven
#print FlatFamilies
#check @flat_of_exact
#check @FlatFamilies.value
#print axioms seven
#print axioms flat_of_exact
#print axioms FlatFamilies.value
