module

public import Ruler170.ShareZero

/-!
# A cover with fixed directions and no free projection variables

Choose the grid, both directions and the unsmoothed test functions
before the variance. At variance zero use the explicit atomic profiles.
For positive variances both profiles precede the competing measure.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

structure Point where
  grid : Grid
  axes : Axes
  k : Tilt
  p : Profiles k
  s : Setting
  d : Localization.Data s.a s.b s.μ
  w : Corners s

def Rows (q : Point) : Prop :=
  q.s.Estimates q.d q.w q.k q.p.T q.grid (q.p.horizontal q.axes q.s)
    (q.p.vertical q.axes q.s)

def Range (test : Point → Prop) (P : Grid) (A : Axes) (W Y : Test)
    {k : Tilt} (p : Profiles k) (v : ℝ) : Prop :=
  ∀ s : Setting, s.V = v → 0.62660077360 ≤ s.a → s.a ≤ 0.62660077362 →
    0.16 ≤ s.b → s.b ≤ 0.1601971606 →
    ∀ d : Localization.Data s.a s.b s.μ, ∃ w : Corners s,
      w.W = W ∧ w.Y = Y ∧ w.Recurrence ∧ hill w ∧ p.Checks w A ∧ test ⟨P,A,k,p,s,d,w⟩

def Cover (test : Point → Prop) : Prop :=
  ∃ (P : Grid) (A : Axes) (W Y : Test), P.Valid ∧
    Range test P A W Y Zero.profiles 0 ∧
    ∀ v ∈ Ioc (0:ℝ) 0.0000163, ∃ (k : Tilt) (p : Profiles k),
      p.Admissible v ∧ Range test P A W Y p v

theorem Cover.weaken {f g : Point → Prop} (h : Cover f) (e : ∀ q, f q → g q) : Cover g := by
  obtain ⟨P,A,W,Y,r,z,b⟩ := h
  have E {k : Tilt} (p : Profiles k) (v : ℝ) (u : Range f P A W Y p v) :
      Range g P A W Y p v := by
    intro s a l j m n d
    obtain ⟨w,t,y,q,x,c,F⟩ := u s a l j m n d
    exact ⟨w,t,y,q,x,c,e _ F⟩
  refine ⟨P,A,W,Y,r,E _ _ z,fun v hv ↦ ?_⟩
  obtain ⟨k,p,x,y⟩ := b v hv
  exact ⟨k,p,x,E _ _ y⟩

theorem wide (h : Cover Rows) : WideBlocks := by
  obtain ⟨P,A,W,Y,r,z,b⟩ := h
  refine ⟨P,W,Y,r,fun v hv ↦ ?_⟩
  have F : ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Range Rows P A W Y p v := by
    rcases hv.1.eq_or_lt with e|e
    · subst v
      exact ⟨Zero.tilt,Zero.profiles,Zero.admissible,z⟩
    exact b v ⟨e,hv.2⟩
  obtain ⟨k,p,a,u⟩ := F
  refine ⟨k,p.T,a.kernel,fun s m l j x y d ↦ ?_⟩
  obtain ⟨w,t,n,q,f,c,R⟩ := u s m l j x y d
  exact ⟨w,p.horizontal A s,p.vertical A s,t,n,p.charges w A d l f a.1 c R,q⟩

end Ruler170.Shares
#print axioms Ruler170.Shares.wide
