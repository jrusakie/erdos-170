module

public import Ruler170.Assembly

/-!
# Seven rational strips for the cluster estimate

Each row specifies a lower affine bound m for the terms independent of
the energy, an upper affine bound j for a squared coupling, and the
permitted leakage h. The norm and the variance are not discretized.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Cluster
open Ruler170.Assembly

structure Row where
  m₀ : ℝ
  m₁ : ℝ
  j₀ : ℝ
  j₁ : ℝ
  h₀ : ℝ
  h₁ : ℝ

namespace Row
variable (p : Row)

def m (v : ℝ) := p.m₀ - p.m₁*v
def j (v : ℝ) := p.j₀ + p.j₁*v
def h (v : ℝ) := p.h₀ + p.h₁*v

def slack (d v : ℝ) := (p.m v-p.j v-740*v-d)*v - p.h v

def Good (v d : ℝ) := 0 ≤ p.j v ∧ 0.063032*p.j v ≤ 0.072^2 ∧ 0 ≤ p.slack d v

def Ends (l r d : ℝ) :=
  0 ≤ p.m₁+p.j₁+740 ∧ 0 ≤ p.j₁ ∧ 0 ≤ p.j l ∧ 0.063032*p.j r ≤ 0.072^2 ∧
  0 ≤ p.slack d l ∧ 0 ≤ p.slack d r

theorem cover {v l r d : ℝ} (t : p.Ends l r d) (a : l ≤ v) (b : v ≤ r) : p.Good v d := by
  obtain ⟨k,s,c,e,f,g⟩ := t
  refine ⟨c.trans (add_le_add_right (mul_le_mul_of_nonneg_left a s) _),
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left b s) _) (by norm_num)).trans e,?_⟩
  have E := mul_nonneg k (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
  unfold slack m j h at f g ⊢
  rcases le_total 0 (p.m₀-p.j₀-p.h₁-d-(p.m₁+p.j₁+740)*(l+r)) with u|u
  · linarith only [f,E,mul_nonneg u (sub_nonneg.mpr a)]
  linarith only [g,E,mul_nonpos_of_nonpos_of_nonneg u (sub_nonneg.mpr b)]

end Row

def rowA : Row := ⟨0.47561,780,0.00889,4485,0.000001051,0⟩
def rowB : Row := ⟨0.4482,958,0.00705,4761,0.000000468,0⟩
def rowC : Row := ⟨0.4327,1224,0.00493,5107,0.000000147,0⟩
def rowG : Row := ⟨0.3714,0,0.0112,0,0,0.02512⟩
def rowM : Row := ⟨0.2586,0,0.00046,0,0,0.04438⟩
def rowN : Row := ⟨0.2466,0,0.00036,0,0,0.02249⟩
def rowU : Row := ⟨0.2505123,0,0.00000326,0,0,0.00000746⟩

def row (v : ℝ) : Row :=
  if cut 358 ≤ v then
    if 0.00001122 ≤ v then rowA
    else if 0.00000651 ≤ v then rowB
    else if 0.0000015 ≤ v then rowC else rowG
  else if v ≤ cut 20000 then rowU
  else if cut 430 ≤ v then rowM else rowN

def pay (v : ℝ) : ℝ :=
  if cut 358 ≤ v then 0.3042 else if v ≤ cut 20000 then 0.250501 else 0.2086

private theorem strips :
    rowA.Ends 0.00001122 0.0000163 0.3042 ∧
    rowB.Ends 0.00000651 0.00001122 0.3042 ∧
    rowC.Ends 0.0000015 0.00000651 0.3042 ∧
    rowG.Ends (cut 358) 0.0000015 0.3042 ∧
    rowM.Ends (cut 430) (cut 358) 0.2086 ∧
    rowN.Ends (cut 20000) (cut 430) 0.2086 ∧
    rowU.Ends 0 (cut 20000) 0.250501 := by
  norm_num [Row.Ends,Row.slack,Row.h,Row.j,Row.m,cut,rowA,rowB,rowC,rowG,rowM,rowN,rowU]

theorem checked (v : ℝ) (p : 0 ≤ v) (q : v ≤ 0.0000163) : (row v).Good v (pay v) := by
  obtain ⟨A,B,C,G,M,N,U⟩ := strips
  unfold row pay
  by_cases t : cut 358 ≤ v
  · rw [ite_eq_left t,ite_eq_left t]
    split_ifs with a b c
    · exact rowA.cover A a q
    · exact rowB.cover B b (le_of_not_ge a)
    · exact rowC.cover C c (le_of_not_ge b)
    exact rowG.cover G t (le_of_not_ge c)
  rw [ite_eq_right t,ite_eq_right t]
  by_cases s : v ≤ cut 20000
  · rw [ite_eq_left s,ite_eq_left s]
    exact rowU.cover U p s
  rw [ite_eq_right s,ite_eq_right s]
  split_ifs with h
  · exact rowM.cover M h (le_of_not_ge t)
  exact rowN.cover N (le_of_not_ge s) (le_of_not_ge h)

end Ruler170.Cluster
#print axioms Ruler170.Cluster.checked
