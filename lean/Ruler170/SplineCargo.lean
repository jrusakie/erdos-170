module

public import Ruler170.SplineTwin

/-! Suma de modos, cada uno con su propia banda verificada. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra

def moreA : Cargo → Track
  | [] => nilTrack
  | (_,m)::ms => (primary m).add (moreA ms)

def moreB : Cargo → Track
  | [] => nilTrack
  | (_,m)::ms => (secondary m).add (moreB ms)

noncomputable section

theorem single {m : Mode} {g : Gauge} {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (arc : InArc μ m.s) (band : (g.belt m.s.k).Holds μ (fold μ))
    (d : Extra.check g m = true) :
    Twin μ (primary m) (secondary m) (-(m.bid:ℝ)) := by
  simp only [Extra.check,Bool.and_eq_true] at d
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
  obtain ⟨j,k⟩ := Extra.deviations a b
  obtain ⟨v,q,r⟩ := Extra.credit a c
  have H := box_upper l h (C := m.c) (U := m.u) (of_decide_eq_true f)
  have pay := price_mono g.nn p v q j k H r
  have pos' : 0 < (m.c:ℝ)+Extra.scale g m := q.trans_le (add_le_add_right v _)
  obtain ⟨p₁,p₂⟩ := modes shared h m rfl
  apply Twin.of_offer hf hc ctx (f := vector (angle m.s.k) m.x m.y)
    (g := (m.c:ℝ) • Trees.wave (angle m.s.k)) _ p₁ p₂
  exact (cartesian t g.nn p (show (0:ℝ) ≤ m.a by exact_mod_cast ha) (Or.inr u)
    m.x m.y m.c pos').convert (fun _ ↦ rfl) (fun _ ↦ rfl) pay

theorem collected {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) {M : Cargo}
    (h : Present μ M) (d : Extra.valid M = true) :
    Twin μ (moreA M) (moreB M) (-(rebate M:ℝ)) := by
  induction M with
  | nil => simpa [rebate,moreA,moreB] using Twin.zero (μ := μ)
  | cons gm ms ih =>
    obtain ⟨g,m⟩ := gm
    rw [Present] at h
    rw [Extra.valid,Bool.and_eq_true] at d
    rw [moreA,moreB,rebate,Int.cast_add,neg_add]
    exact (single hf hc h.1 h.2.1 d.1).add (ih h.2.2 d.2)

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @collected
#print axioms single
#print axioms collected
