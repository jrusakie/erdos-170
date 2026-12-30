module

public import Ruler170.SpillTrial

/-! Verificación de minorantes afines de la adjunta en las coordenadas de cada panel. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

namespace Chord

def den : ℤ := 2000*B

def delta (u : Panel) (m n : ℤ) :=
  Enclose.add (Enclose.mul den (Exact.Short.scaled u.z))
    (Enclose.mul (-(D:ℤ)) [m*(u.l+u.r:ℤ)+2*n*B, m*((u.r:ℤ)-u.l)])

theorem identity (u : Panel) (h : u.valid = true) (x : ℝ) (m n : ℤ) :
    eval (delta u m n) (arg u x) / (((D:ℤ)*den:ℤ):ℝ) =
    height u x - (m*x+n)/1000 := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast Enclose.valid u h)
  have T : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  have G := base_pos
  rw [delta,eval_add,eval_mul,eval_mul,height,eval,eval,eval,Int.cast_neg,Int.cast_mul]
  simp only [den,arg,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  field_simp
  ring

def check (l r : ℕ) (m n : ℤ) (depth : ℕ) :=
  dual.rows.all (fun u ↦ inspect u l r (delta u m n) ((D:ℤ)*den) ⟨0,2000000⟩ depth)

theorem cert {l r : ℕ} {m n : ℤ} {depth : ℕ} (a : check l r m n depth = true)
    (x : ℝ) (f : x ∈ Icc b₀ 1) (g : x ∈ Icc (edge l) (edge r)) :
    (m*x+n)/1000 ≤ dual.val x := by
  have ok := Data.ok dual_ok
  obtain ⟨u,h,i,e⟩ := Chain.present ok f
  have p := (Chain.inside ok h).2.1
  have pos : 0 < (((D:ℤ)*den:ℤ):ℝ) := by
    exact_mod_cast (show 0 < (D:ℤ)*den by decide +kernel)
  have E := inspect_ok p i g pos (List.all_eq_true.mp a u h)
  rw [identity u p] at E
  have L := (from_box E).1
  change _ ≤ (Exact.Short.curve dual.rows).val x / ((1:ℕ):ℝ)
  rw [e,Nat.cast_one,div_one]
  norm_num at L
  linarith only [L]

theorem narrow : check (19*10^43) (46*10^43) 2800 (-339) 4 = true := by decide +kernel

theorem middle : check (24*10^43) (53*10^43) 2000 (-199) 4 = true := by decide +kernel

theorem late : dual.check (31*10^43) B ⟨501000,1350000⟩ 4 = true := by decide +kernel

end Chord

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Chord.cert
#check @Chord.narrow
#check @Chord.middle
#check @Chord.late
#print axioms Chord.cert
#print axioms Chord.narrow
#print axioms Chord.middle
#print axioms Chord.late
