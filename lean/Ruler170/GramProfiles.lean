module

public import Ruler170.GramWindow

/-!
# Exact upper-triangle profiles of the Schur form

The signed lag is nonpositive on this triangle. The sum coordinate
can reach 2830, so its profiles are indexed by natural numbers. The
factorization follows report 2-2 and makes no rounding assumption.
-/

@[expose] public section
noncomputable section
open Real

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares
open Ruler170.Stationary (b₀)
open Ruler170.Gram.Digits

def lagCell (i j : Cell) : Cell :=
  ⟨j.val-i.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

def antiIndex (i j : Cell) : ℕ := 2*i.val + (lagCell i j).val

def antiCoord (m : ℕ) : ℝ := 2*Spectral.origin + ((m:ℝ)+1)*dx

def rowTheta (i : Cell) : ℝ := exp (-4*(i.val:ℝ)*dx)
def rowEta (i : Cell) : ℝ := exp (4*(i.val:ℝ)*dx)

variable {i j : Cell}

theorem antiIndex_eq (ij : i ≤ j) : antiIndex i j = i.val+j.val := by
  change 2*i.val + (j.val-i.val) = i.val+j.val
  rw [two_mul,add_assoc,Nat.add_sub_of_le (show i.val ≤ j.val from ij)]

theorem antiIndex_lt (ij : i ≤ j) : antiIndex i j < 2831 := by
  rw [antiIndex_eq ij]
  omega

theorem antiIndex_last : antiIndex ⟨1415,by decide⟩ ⟨1415,by decide⟩ = 2830 := by
  rw [antiIndex_eq le_rfl]
  rfl

theorem cast_lagCell (ij : i ≤ j) :
    ((lagCell i j).val : ℝ) = (j.val:ℝ) - (i.val:ℝ) :=
  Nat.cast_sub (show i.val ≤ j.val from ij)

theorem lag_upper (ij : i ≤ j) :
    Band.lag i j = -((lagCell i j).val:ℝ)*dx := by
  rw [Band.lag,cast_lagCell ij]
  ring

theorem lag_first (ij : i ≤ j) : Band.lag i j = Band.lag 0 (lagCell i j) := by
  rw [lag_upper ij]
  simp [Band.lag]

theorem first_entries (ij : i ≤ j) :
    Band.compressed i j = Band.compressed 0 (lagCell i j) ∧
    Band.D i j = Band.D 0 (lagCell i j) ∧ E i j = E 0 (lagCell i j) := by
  simp only [Band.compressed,Band.D,E,lag_first ij,and_self]

theorem kr_first (ij : i ≤ j) : kr i j = kr 0 (lagCell i j) := by
  have h : i = j ↔ (0 : Cell) = lagCell i j := by
    change i.val ≤ j.val at ij
    simp only [Fin.ext_iff,Fin.val_zero,lagCell]
    omega
  simp only [kr,h]

theorem level_first (ij : i ≤ j) :
    level i j = level 0 (lagCell i j) + 2*(i.val:ℝ)*dx := by
  rw [sum_coord,sum_coord,cast_lagCell ij]
  simp only [Fin.val_zero,Nat.cast_zero]
  ring

theorem level_anti (ij : i ≤ j) : level i j = antiCoord (antiIndex i j) := by
  rw [sum_coord,antiCoord,antiIndex_eq ij,Nat.cast_add]

/-- The theta term comes from exp (-2*lag), since lag is i-j times dx. -/
theorem cosh_lag (ij : i ≤ j) :
    cosh (2*Band.lag i j) =
      rowTheta i * (exp (2*(antiIndex i j:ℝ)*dx)/2) +
      rowEta i * (exp (-2*(antiIndex i j:ℝ)*dx)/2) := by
  have p : -4*(i.val:ℝ)*dx + 2*(antiIndex i j:ℝ)*dx = -(2*Band.lag i j) := by
    rw [antiIndex_eq ij,Nat.cast_add,Band.lag]
    ring
  have q : 4*(i.val:ℝ)*dx + -2*(antiIndex i j:ℝ)*dx = 2*Band.lag i j := by
    rw [antiIndex_eq ij,Nat.cast_add,Band.lag]
    ring
  rw [rowTheta,rowEta,← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add,p,q,cosh_eq]
  ring

def profileTau (a : ℝ) (d : Cell) : ℝ :=
  (diagonalTerm a - (Gram.margin + 5*Gram.edge^2/(4*gap a)))*kr 0 d +
    a*Band.compressed 0 d + E 0 d/(2*a) - (5*a^2/gap a)*Band.D 0 d

namespace Plan
variable (A : Plan)

def xi (r : ℝ) (d : Cell) : ℝ := A.diag r 0 d

def antiTap (r : ℝ) (m : ℕ) : ℝ :=
  tap hyper A.H.val (antiCoord m) + r*tap hyper A.P.val (antiCoord m)

def zMinus (r : ℝ) (m : ℕ) : ℝ := exp (2*(m:ℝ)*dx)/2 * A.antiTap r m
def zPlus (r : ℝ) (m : ℕ) : ℝ := exp (-2*(m:ℝ)*dx)/2 * A.antiTap r m

def profileU (i : Cell) : ℝ := coeff A.axes.u i
def profileW (i : Cell) : ℝ := coeff A.axes.v i / 2

theorem diag_profile (r : ℝ) (ij : i ≤ j) :
    A.diag r i j = rowTheta i * A.xi r (lagCell i j) := by
  rw [xi,diag,diag,lag_first ij,level_first ij,rowTheta]
  rw [show -2*(level 0 (lagCell i j) + 2*(i.val:ℝ)*dx - 2*b₀) =
    -4*(i.val:ℝ)*dx + -2*(level 0 (lagCell i j) - 2*b₀) by ring,exp_add,mul_assoc]

theorem anti_profile (r : ℝ) (ij : i ≤ j) :
    A.anti r i j = rowTheta i * A.zMinus r (antiIndex i j) +
      rowEta i * A.zPlus r (antiIndex i j) := by
  rw [anti,cosh_lag ij,level_anti ij,zMinus,zPlus,antiTap]
  ring

theorem sign_profiles (a r : ℝ) (ij : i ≤ j) :
    A.sign a r i j =
      profileTau a (lagCell i j) +
      rowTheta i * (A.xi r (lagCell i j) + A.zMinus r (antiIndex i j)) +
      rowEta i * A.zPlus r (antiIndex i j) -
      A.profileU i * A.profileU j - A.profileW i * A.profileW j := by
  obtain ⟨band,grad,pair⟩ := first_entries ij
  have unit : Gram.unit i j = kr i j := rfl
  rw [sign,Gram.schur,Gram.combine,matrix,unit,kr_first ij,band,grad,pair,
    A.diag_profile r ij,A.anti_profile r ij,profileTau,rank]
  unfold profileU profileW
  ring

end Plan

/-- The integer formula uses exactly the same four indices i,j,d,m. -/
theorem matrix_profiles (T : UpperTables) (ij : i ≤ j) :
    T.matrix i j =
      T.tau.entry rowBase (lagCell i j).val +
      T.theta.entry rowBase i.val * (T.xi.entry rowBase (lagCell i j).val +
        T.zMinus.entry rowBase (antiIndex i j)) +
      T.eta.entry rowBase i.val * T.zPlus.entry rowBase (antiIndex i j) -
      T.u.entry rowBase i.val * T.u.entry rowBase j.val -
      T.w.entry rowBase i.val * T.w.entry rowBase j.val := by
  rw [UpperTables.matrix,ite_eq_left ij,UpperTables.coeff,
    Nat.add_sub_of_le (show i.val ≤ j.val from ij)]
  rfl

end Ruler170.Wirtinger.Trace

#check @Ruler170.Wirtinger.Trace.lag_upper
#check @Ruler170.Wirtinger.Trace.antiIndex_lt
#check @Ruler170.Wirtinger.Trace.antiIndex_last
#check @Ruler170.Wirtinger.Trace.Plan.sign_profiles
#check @Ruler170.Wirtinger.Trace.matrix_profiles
#print axioms Ruler170.Wirtinger.Trace.lag_upper
#print axioms Ruler170.Wirtinger.Trace.antiIndex_lt
#print axioms Ruler170.Wirtinger.Trace.antiIndex_last
#print axioms Ruler170.Wirtinger.Trace.cosh_lag
#print axioms Ruler170.Wirtinger.Trace.Plan.sign_profiles
#print axioms Ruler170.Wirtinger.Trace.matrix_profiles
