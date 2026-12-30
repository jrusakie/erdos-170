module

public import Ruler170.LaplaceGauge

/-! Precio de una cuerda y un disco combinados en una banda suministrada. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

def shaped (g : Gauge) (m : Mode) := decide
  (2 ≤ m.s.k ∧ m.s.k ≤ 40 ∧ 0 ≤ m.a ∧ m.s.l ≤ 6284 ∧ m.s.h ≤ 6284 ∧
   m.s.l ≤ m.s.h ∧ 0 < g.hi ∧ m.s.h-m.s.l ≤ 3100 ∧ m.x^2 + m.y^2 ≤ (m.z:ℤ)^2)

def discount (g : Gauge) (m : Mode) : Bool :=
  let n : ℤ := (m.s.h-m.s.l:ℕ)
  let l : ℤ := g.lo
  let h : ℤ := g.hi
  decide (m.v*(l+h)*S ≤ m.a*(cs n 2000 - tol)*10000 ∧ 0 < m.c+m.v ∧
    10^8*(m.dx^2+m.dy^2) ≤ 4*(m.c+m.v)*(m.v*l*h - (m.u+m.bid)*10^8))

def check (g : Gauge) (m : Mode) :=
  shaped g m && m.components && discount g m && boxCheck m.s.k m.c m.u

noncomputable section

def scale (g : Gauge) (m : Mode) := (m.a:ℝ)*cos m.s.arc.radius/(g.l+g.h)

variable {m : Mode} {g : Gauge}

theorem deviations (a : shaped g m = true) (d : m.components = true) :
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

theorem credit (a : shaped g m = true) (d : discount g m = true) :
    (m.v:ℝ) ≤ scale g m ∧ 0 < (m.c:ℝ)+m.v ∧
      (m.dx:ℝ)^2 + (m.dy:ℝ)^2 ≤ 4*((m.c:ℝ)+m.v) *
        (m.v*g.l*g.h - m.u - m.bid) := by
  obtain ⟨_,_,p,_,h,_,hi,_⟩ := of_decide_eq_true a
  obtain ⟨t,c,z⟩ := of_decide_eq_true d
  let n : ℤ := (m.s.h-m.s.l:ℕ)
  have e : n.natAbs ≤ 64*2000 := by unfold n; omega
  have E : m.s.arc.radius = (n:ℝ)/((2000:ℕ):ℝ) := by simp [Slice.arc,n]
  have F := (abs_le.mp (cs_error (by decide : 0 < 2000) e)).2
  rw [← E] at F
  have J := mul_le_mul_of_nonneg_left F (show (0:ℝ) ≤ m.a by exact_mod_cast p)
  have H : (m.v:ℝ)*((g.lo:ℝ)+g.hi)*S ≤
      m.a*((cs n 2000:ℝ)-tol)*10000 := by exact_mod_cast t
  have Z : 10^8*((m.dx:ℝ)^2+(m.dy:ℝ)^2) ≤ 4*((m.c:ℝ)+m.v) *
      (m.v*(g.lo:ℝ)*g.hi - ((m.u:ℝ)+m.bid)*10^8) :=
    by exact_mod_cast z
  refine ⟨?_,by exact_mod_cast c,?_⟩
  · rw [scale,le_div_iff₀ (add_pos_of_nonneg_of_pos g.nn (Gauge.pos hi))]
    apply le_of_mul_le_mul_left _ pos
    unfold Gauge.l Gauge.h
    linarith only [H,J]
  unfold Gauge.l Gauge.h
  linarith only [Z]

theorem issued {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (arc : InArc μ m.s) (band : (g.belt m.s.k).Holds μ (fold μ))
    (d : check g m = true) :
    Joint μ (leftColumn library.read m) (rightColumn library.read m) (-(m.bid:ℝ)) := by
  simp only [check,Bool.and_eq_true] at d
  obtain ⟨⟨⟨a,b⟩,c⟩,f⟩ := d
  obtain ⟨l,h,ha,_,_,_,hi,wide,z⟩ := of_decide_eq_true a
  let Γ := [m.s.atom,g.belt m.s.k]
  have ctx : Assumptions μ (fold μ) Γ :=
    (cons _ _).mpr ⟨arc,(cons _ _).mpr ⟨band,nil _ _⟩⟩
  have p := Gauge.pos hi
  have t := supplied.1 _ l h
  have u : Direction chart Γ (angle m.s.k) (g.l^2) (g.h^2)
      m.s.arc.center m.s.arc.radius := by
    refine ⟨t,sq_nonneg _,pow_pos p _,by simp [Γ,Gauge.belt],List.mem_cons_self,?_⟩
    change ((m.s.h-m.s.l:ℕ):ℝ)/2000 ≤ π/2
    have H : ((m.s.h-m.s.l:ℕ):ℝ) ≤ 3100 := by exact_mod_cast wide
    linarith only [H,pi_gt_d20]
  obtain ⟨j,k⟩ := deviations a b
  obtain ⟨v,q,r⟩ := credit a c
  have H := box_upper l h (C := m.c) (U := m.u) (of_decide_eq_true f)
  have pay := price_mono g.nn p v q j k H r
  have pos' : 0 < (m.c:ℝ)+scale g m := q.trans_le (add_le_add_right v _)
  apply joint h z shared hf hc ctx
  exact (cartesian t g.nn p (show (0:ℝ) ≤ m.a by exact_mod_cast ha) (Or.inr u)
    m.x m.y m.c pos').convert (fun _ ↦ rfl) (fun _ ↦ rfl) pay

theorem on_arc {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (band : g.Band m.s.k)
    (arc : InArc μ m.s) (d : check g m = true) :
    Joint μ (leftColumn library.read m) (rightColumn library.read m) (-(m.bid:ℝ)) :=
  issued hf hc arc (band.holds hf hc) d

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @issued
#check @on_arc
#print axioms issued
#print axioms on_arc
