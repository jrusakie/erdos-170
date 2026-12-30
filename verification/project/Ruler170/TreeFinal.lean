module

public import Ruler170.TreePicks

/-!
# From the 27 specified objectives to all 33 readout inequalities

Every input below has exactly the shape of one objective in
the archive. The two moment tests use the signs of those
objectives. The margins apply before any division by the mass.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization Ruler170.Reduction

def raw (L : Leaf) (k : Pick) : Context :=
  [down initialWindow L.low,up (closed 0 0.05) 0.63028717,
   down (polynomial k.r 0 (-1) 0) (-(min L.fst 0.004616)),
   down (polynomial k.s k.u k.v (-1)) (1/10^14-L.sq),
   up (closed 0.015 0.16) (L.low*0.109788),up (closed 0.02 0.16) (L.low*0.050249),
   up (closed 0.025 0.16) (L.low*0.029782),
   up (closed 0.03 k.d3) (min (L.low*0.019933) L.f30),
   up (closed 0.035 0.16) (L.low*0.014121),up (closed 0.04 k.d4) (L.low*0.010457),
   up (closed 0.05 k.d5) (min 0.004008 L.g16),
   up (closed 0.05 0.18) (min 0.004031 L.g18),up (closed 0.05 0.20) 0.007665,
   up (closed 0.06 0.16) 0.002731,up (closed 0.08 0.16) 0.001507,
   up (closed 0.10 0.16) 0.000956,up (closed 0.12 0.16) 0.000679,
   up (closed 0.14 0.16) 0.000645,up (closed 0 0.16) L.top,
   wasteUp (closed 0.16 1) (min 0.000735 (2*L.low*0.00059053)),
   wasteUp (closed 0.20 1) (min 0.000301 (2*L.low*0.00024125)),
   wasteUp (closed 0.40 1) 0.000095,
   down (expr 0.18 c₁) L.l18,down (expr 0.20 c₂) L.l20,
   up (expr 0.18 c₁) L.u18,up (expr 0.20 c₂) L.u20,up (expr 0.22 c₃) L.u22]

def finalRows : Alternatives := selections.map fun z ↦ raw z.1 z.2

theorem raw_length (L : Leaf) (k : Pick) : (raw L k).length = 27 := rfl
theorem final_count : finalRows.length = 12 := rfl

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : Leaf} {k : Pick}

theorem Pick.Fits.moments (p : k.Fits L) (c : μ.real univ ≤ 2)
    (m : -(min L.fst 0.004616) ≤ action μ (polynomial k.r 0 (-1) 0))
    (q : 1/10^14-L.sq ≤ action μ (polynomial k.s k.u k.v (-1))) :
    action μ first ≤ L.fst ∧ action μ first ≤ 0.004616 ∧ action μ (square L.pos) ≤ L.sq := by
  have E := transfer (g := first) (e := 0) c
    (f := polynomial k.r 0 (-1) 0) (fun x ↦ by rw [add_zero]; exact p.linear x) le_rfl
  have J := transfer (g := square L.pos) (e := 2/10^16) c p.second (by norm_num)
  have f : action μ first ≤ min L.fst 0.004616 := by linarith only [m,E]
  exact ⟨(le_min_iff.mp f).1,(le_min_iff.mp f).2,by linarith only [q,J]⟩

theorem smaller {x y z b : ℝ} (s : y ≤ z) (u : μ.real (Icc x z) ≤ b) :
    μ.real (Icc x y) ≤ b :=
  (measureReal_mono (Icc_subset_Icc_right s)).trans u

theorem read_rows (p : k.Fits L) (c : μ.real univ ≤ 2)
    (h : Assumptions μ ν (raw L k)) : Assumptions μ ν (common ++ particular L) := by
  simp only [raw,cons,nil,and_true,up_iff,down_iff,waste_iff,closed_eval,initial_eval] at h
  obtain ⟨low,high,m,q,t15,t20,t25,t30,t35,t40,g16,g18,g20,s6,s8,s10,s12,s14,
    top,z16,z20,z40,l18,l20,u18,u20,u22⟩ := h
  obtain ⟨mL,mC,sq⟩ := p.moments μ c m q
  have is : initial μ ≤ 0.63028717 := by
    rw [initial]
    exact (measureReal_mono (show Ico (0:ℝ) (1/20) ⊆ Icc (0:ℝ) 0.05 from
      fun x a ↦ ⟨a.1,a.2.le.trans (by norm_num)⟩)).trans high
  have T := le_min_iff.mp (smaller μ p.w3.1 t30)
  have G := le_min_iff.mp (smaller μ p.w5.1 g16)
  have U := le_min_iff.mp g18
  have Z := le_min_iff.mp z16
  have W := le_min_iff.mp z20
  have tail_bound {x u : ℝ} (a : μ.real (Icc x 0.16) ≤ L.low*u) (b : 0 ≤ u) :
      μ.real (Icc x 0.16) ≤ initial μ*u := a.trans (mul_le_mul_of_nonneg_right low b)
  apply (append μ ν).mpr
  constructor
  · simp only [common,cons,nil,and_true,up_iff,waste_iff,tail_iff,closed_eval,initial_eval]
    exact ⟨is,mC,tail_bound t15 (by norm_num),tail_bound t20 (by norm_num),
      tail_bound t25 (by norm_num),tail_bound T.1 (by norm_num),tail_bound t35 (by norm_num),
      tail_bound (smaller μ p.w4.1 t40) (by norm_num),G.1,U.1,g20,s6,s8,s10,s12,s14,Z.1,W.1,z40⟩
  simp only [particular,cons,nil,and_true,up_iff,down_iff,waste_iff,closed_eval,initial_eval]
  exact ⟨low,sq,mL,T.2,G.2,U.2,top,l18,l20,u18,u20,u22,Z.2,W.2⟩

theorem read_all (c : μ.real univ ≤ 2) (h : Outcome μ ν finalRows) : Outcome μ ν targets := by
  obtain ⟨_,u,f⟩ := h
  obtain ⟨z,e,rfl⟩ := List.mem_map.mp u
  obtain ⟨a,b⟩ := selected e
  exact ⟨_,List.mem_map.mpr ⟨z.1,a,rfl⟩,read_rows μ ν b c f⟩

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.read_all
