module

public import Ruler170.TreeTurnBands

/-!
# Integer tests for Cartesian rows

A chord may be used only when its exact slice occurs in the local
context. A disk without a chord has weight parameter a = 0.
The disk centre is recovered analytically by cartesian.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt Ruler170.Branches.Trees.Even

structure Mode where
  s : Slice
  a : ℤ
  x : ℤ
  y : ℤ
  c : ℤ
  z : ℕ
  v : ℤ
  dx : ℤ
  dy : ℤ
  u : ℤ
  bid : ℤ

namespace Mode

def allowed (m : Mode) (P : List Slice) : Bool :=
  decide (2 ≤ m.s.k ∧ m.s.k ≤ 40 ∧ 0 ≤ m.a ∧
    m.s.l ≤ 6284 ∧ m.s.h ≤ 6284 ∧ (m.a = 0 ∨ m.s ∈ P ∧ m.s.valid = true) ∧
    m.x^2 + m.y^2 ≤ (m.z:ℤ)^2)

def components (m : Mode) : Bool :=
  let n : ℤ := (m.s.l+m.s.h:ℕ)
  decide (|(S:ℤ)*m.x - m.a*cs n 2000| + m.a*tol ≤ m.dx*S ∧
          |(S:ℤ)*m.y - m.a*sn n 2000| + m.a*(2*(tol:ℤ)) ≤ m.dy*S)

def discount (m : Mode) : Bool :=
  let n : ℤ := (m.s.h-m.s.l:ℕ)
  let l : ℤ := (band m.s.k).1
  let h : ℤ := (band m.s.k).2
  decide (m.v*(l+h)*S ≤ m.a*(cs n 2000 - tol)*10000 ∧ 0 < m.c+m.v ∧
    10^8*(m.dx^2+m.dy^2) ≤ 4*(m.c+m.v)*(m.v*l*h - (m.u+m.bid)*10^8))

def check (P : List Slice) (m : Mode) : Bool :=
  m.allowed P && m.components && m.discount && boxCheck m.s.k m.c m.u

noncomputable section

def σ (m : Mode) := (m.a:ℝ)*cos m.s.arc.radius/(low m.s.k + high m.s.k)
def primary (m : Mode) := planar (angle m.s.k) m.x m.y
def secondary (m : Mode) := axial (angle m.s.k) m.c

variable {m : Mode} {P : List Slice}

theorem deviations (a : m.allowed P = true) (d : m.components = true) :
    |(m.x:ℝ) - m.a*cos m.s.arc.center| ≤ m.dx ∧
    |(m.y:ℝ) - m.a*sin m.s.arc.center| ≤ m.dy := by
  obtain ⟨_,_,p,l,h,_⟩ := of_decide_eq_true a
  obtain ⟨x,y⟩ := of_decide_eq_true d
  let n : ℤ := (m.s.l+m.s.h:ℕ)
  have e : n.natAbs ≤ 60*2000 := by unfold n; omega
  have E : m.s.arc.center = (n:ℝ)/((2000:ℕ):ℝ) := by
    simp [Slice.arc,n]
  rw [E]
  exact ⟨scaled_error p (cs_error (by decide : 0 < 2000) (e.trans (by decide))) x,
    scaled_error p (by simpa using sn_error (by decide : 0 < 2000) e :
      |(sn n 2000:ℝ) - (S:ℝ)*sin ((n:ℝ)/((2000:ℕ):ℝ))| ≤ ((2*(tol:ℤ):ℤ):ℝ)) y⟩

theorem credit (a : m.allowed P = true) (d : m.discount = true) :
    (m.v:ℝ) ≤ m.σ ∧ 0 < (m.c:ℝ)+m.v ∧
      (m.dx:ℝ)^2 + (m.dy:ℝ)^2 ≤ 4*((m.c:ℝ)+m.v) *
        (m.v*low m.s.k*high m.s.k - m.u - m.bid) := by
  obtain ⟨_,_,p,_,h,_⟩ := of_decide_eq_true a
  obtain ⟨t,c,z⟩ := of_decide_eq_true d
  let n : ℤ := (m.s.h-m.s.l:ℕ)
  have e : n.natAbs ≤ 64*2000 := by unfold n; omega
  have E : m.s.arc.radius = (n:ℝ)/((2000:ℕ):ℝ) := by simp [Slice.arc,n]
  have F := (abs_le.mp (cs_error (by decide : 0 < 2000) e)).2
  rw [← E] at F
  have J := mul_le_mul_of_nonneg_left F (show (0:ℝ) ≤ m.a by exact_mod_cast p)
  have H : (m.v:ℝ)*(((band m.s.k).1:ℝ)+(band m.s.k).2)*S ≤
      m.a*((cs n 2000:ℝ)-tol)*10000 := by exact_mod_cast t
  have Z : 10^8*((m.dx:ℝ)^2+(m.dy:ℝ)^2) ≤ 4*((m.c:ℝ)+m.v) *
      (m.v*((band m.s.k).1:ℝ)*(band m.s.k).2 - ((m.u:ℝ)+m.bid)*10^8) :=
    by exact_mod_cast z
  refine ⟨?_,by exact_mod_cast c,?_⟩
  · rw [σ,le_div_iff₀ (add_pos_of_nonneg_of_pos (low_nn _) (high_pos _))]
    apply le_of_mul_le_mul_left _ pos
    unfold low high
    linarith only [H,J]
  unfold low high
  linarith only [Z]

theorem offer {p : Schedule} {Γ : Context} (supply : Supply p)
    (known : ∀ s ∈ P, s.atom ∈ Γ ∧ s.belt ∈ Γ) (d : m.check P = true) :
    Offer p Γ m.primary m.secondary m.bid := by
  simp only [check,Bool.and_eq_true] at d
  obtain ⟨⟨⟨a,b⟩,c⟩,f⟩ := d
  obtain ⟨l,h,ha,_,_,w,_⟩ := of_decide_eq_true a
  have u : (m.a:ℝ) = 0 ∨ Direction p Γ (angle m.s.k) (low m.s.k ^ 2)
      (high m.s.k ^ 2) m.s.arc.center m.s.arc.radius := by
    rcases w with r | ⟨r,z⟩
    · exact Or.inl (by exact_mod_cast r)
    exact Or.inr (Slice.direction supply z (known _ r).1 (known _ r).2)
  obtain ⟨j,k⟩ := deviations a b
  obtain ⟨v,q,r⟩ := credit a c
  have H := box_upper l h (C := m.c) (U := m.u) (of_decide_eq_true f)
  have pay := price_mono (low_nn _) (high_pos _) v q j k H r
  have pos' : 0 < (m.c:ℝ)+m.σ := q.trans_le (add_le_add_right v _)
  exact (cartesian (supply.1 _ l h) (low_nn _) (high_pos _) (by exact_mod_cast ha) u
    m.x m.y m.c pos').convert (fun _ ↦ rfl) (fun _ ↦ rfl) pay

end
end Mode
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @Mode.offer
#print axioms Mode.deviations
#print axioms Mode.credit
#print axioms Mode.offer
