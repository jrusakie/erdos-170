module

public import Ruler170.JetVResidual
public import Ruler170.JetYResidual

/-! Recorte por la izquierda del primer nudo y prueba de un resto afín. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Jets.Rim
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem carry {C : Caps} {a d : Pulse} {u : Train} {x : ℝ} (s : C.scan a u d = true)
    (l : edge d.1 ≤ x) (h : x ≤ 2) :
    edge a.1 ≤ x ∧ |E a.2 (x-edge a.1) + read u x - E d.2 (x-edge d.1)| ≤ u.length*1e60 := by
  induction u generalizing a with
  | nil =>
    rw [Caps.scan,beq_iff_eq] at s
    subst a
    simpa [read_nil] using l
  | cons p u ih =>
    rw [Caps.scan,Bool.and_eq_true] at s
    obtain ⟨m,_,k,_⟩ := Caps.cell_ok s.1
    obtain ⟨q,M⟩ := ih s.2
    change edge p.1 ≤ x at q
    refine ⟨(edge_le.mpr m).trans q,?_⟩
    change |E (add (move (p.1-a.1) a.2) p.2) (x-edge p.1) + read u x - _| ≤ _ at M
    rw [E_add] at M
    rw [read_cons,atom,ite_eq_left q,List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
    have W := (advance (p := a.2) m ⟨q,h⟩).trans (Caps.finite _ k)
    constructor <;> linarith only [abs_le.mp M,abs_le.mp W]

def offset : ℕ := 111*10^42

def part (u : Train) := shift offset (crop seam u)

def init (w : Pulse) (m c : ℤ) : Pulse :=
  (offset+w.1,add w.2 [(c-m)*10^176+m*w.1*10^131,m*10^176])

def limit (r : ℤ) : Caps := ⟨r*10^176,r*10^176,r*10^176⟩

def run (r : ℤ) : Pulse → Train → Bool
  | a,[] => decide (offset+seam ≤ a.1)
  | a,p::u => (limit r).cell a p && run r (Caps.step a p) u

theorem done {a : Pulse} {u : Train} {r : ℤ} (k : run r a u = true) :
    ∃ d : Pulse, offset+seam ≤ d.1 ∧ (limit r).scan a u d = true := by
  induction u generalizing a with
  | nil =>
    exact ⟨a,of_decide_eq_true k,by simp [Caps.scan]⟩
  | cons p u ih =>
    rw [run,Bool.and_eq_true] at k
    obtain ⟨d,l,H⟩ := ih k.2
    exact ⟨d,l,by rw [Caps.scan,Bool.and_eq_true]; exact ⟨k.1,H⟩⟩

def job (w : Pulse) (u : Train) (m c r : ℤ) :=
  decide (w.1 ≤ B) && decide ((part u).length ≤ 1000) && run r (init w m c) (part u)

theorem estimate {u v : Train} {C : Caps} {w : Pulse} {m c r : ℤ}
    (l : v.length ≤ 1000) (s : C.scan Caps.origin v w = true)
    (k : job w u m c r = true) {t : ℝ} (h : t ∈ Ico 0.05 b₀) :
    |evalT (v++u) (S*S) (1+t) + (m*t+c)/10000| ≤ (r:ℝ)/10000 + 1e-60 := by
  let a := init w m c
  simp only [job,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨d,R,H⟩ := done k.2
  let x := 1+t+edge offset
  have o : edge offset = 0.111 := by norm_num [edge,offset,B]
  have z : x ∈ Icc (edge xstart) 2 := by
    unfold x
    rw [o,start_value]
    constructor <;> linarith only [h.1,h.2,(axis_bounds centre_mem).2]
  have Lw := edge_le.mpr k.1.1
  rw [edge_end] at Lw
  have p : edge a.1 ≤ x := by
    change edge (offset+w.1) ≤ 1+t+edge offset
    rw [point_add]
    linarith only [h.1,Lw]
  have q : x < edge d.1 := by
    apply lt_of_lt_of_le _ (edge_le.mpr R)
    rw [point_add,seam_value]
    unfold x
    linarith only [h.2]
  have L := Caps.estimate (show (limit r).valid from ⟨le_rfl,le_rfl⟩)
    H z p (fun e ↦ (q.not_ge e).elim)
  have F : (limit r).target x = r*10^176 := by simp [limit,Caps.target]
  have Y : read (part u) x = read u (1+t) := by
    unfold part x
    rw [read_shift,add_sub_cancel_right,read_crop (by rw [seam_value]; linarith only [h.2])]
  have G : E (init w m c).2 (x-edge (init w m c).1) =
      E w.2 (1+t-edge w.1) + ((m:ℝ)*t+c)*10^176 := by
    simp only [init,E_add,point_add,show x-(edge offset+edge w.1)=1+t-edge w.1 by unfold x; ring]
    congr 1
    simp [E_eq,horner,edge,B]
    ring
  rw [F,Y,G,abs_le,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at L
  have P := (carry s (by linarith only [Lw,h.1] : edge w.1 ≤ 1+t)
    (by linarith only [h.2,(axis_bounds centre_mem).2])).2
  rw [show E Caps.origin.2 (1+t-edge Caps.origin.1) = 0 by rfl,zero_add,abs_le] at P
  have N : ((part u).length:ℝ) ≤ 1000 := by exact_mod_cast k.1.2
  have M : (v.length:ℝ) ≤ 1000 := by exact_mod_cast l
  rw [evalT,read_add,S,abs_le]
  push_cast
  constructor <;> linarith only [L.1,L.2,N,P.1,P.2,M]

end Ruler170.Jets.Rim
open Ruler170.Jets.Rim
#check @estimate
#print axioms carry
#print axioms estimate
