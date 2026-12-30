module

public import Mathlib.Tactic

/-!
# Collection of the terms of the dual identity

Universal algebraic step of Appendix D. The ambient real vector space can be
the signed measures with compact support. No discretisation is used. Pairings
are linear maps. The correlation is bilinear and need not be symmetric.
The hypotheses on these maps are the support and convolution relations used
in the paper. Their analytic justification is external to this file.
-/
@[expose] public section
noncomputable section

namespace Ruler170.Identity

/-- `o` is the origin atom, `β` is α', `G` the gap measure, `d` the residual.
`P₀` and `P₁` are the two parts of R₀. `k` acts by convolution, `c` is
correlation, `N` is the symmetric form with KW. The linear forms `r`, `r₂`,
`q` and `l` pair with K(1-U), K₂(1-U), q and K(U_h-k∗U_h), respectively.
`L` and `Y` are the pairings with g_D and KY. -/
structure Terms (X : Type*) [AddCommGroup X] [Module ℝ X] where
  a : ℝ
  β : ℝ
  γ : ℝ
  o : X
  h : X
  p : X
  G : X
  d : X
  e : X
  P₀ : X
  P₁ : X
  k : X →ₗ[ℝ] X
  c : X →ₗ[ℝ] X →ₗ[ℝ] X
  N : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  r : X →ₗ[ℝ] ℝ
  r₂ : X →ₗ[ℝ] ℝ
  q : X →ₗ[ℝ] ℝ
  l : X →ₗ[ℝ] ℝ
  L : X →ₗ[ℝ] ℝ
  Y : X →ₗ[ℝ] ℝ
  symm : ∀ x y, N x y = N y x
  atZero : N o o = 0
  qZero : q o = 0
  first : ∀ x, r x = r₂ x - a * q x - l x

namespace Terms
variable {X : Type*} [AddCommGroup X] [Module ℝ X] (t : Terms X)

def α := t.β - t.γ
def A := t.a + t.α
def H := t.h + t.β • t.p
def u := t.H + t.d
def π := t.o + t.p
def hat := t.G - t.γ • t.o
def D := t.β • t.p + t.d
def Δ := t.G + t.D + t.e
def ν := t.β • t.π + t.hat + t.d + t.e
def g := t.L + t.β • t.Y
def w₂ (x : X) := t.N t.o x - t.q x
def S (x y : X) := t.c x y + t.c y x

/-- Pair against g after omitting the reflected measures on the negative side. -/
def R := t.P₀ + t.P₁ + t.α • t.k t.h + t.A • t.k t.Δ + t.S t.h t.Δ + t.c t.Δ t.Δ

def ρ := t.k (t.h + t.a • t.p) + t.S t.h t.p
def U₂ := t.k t.p + t.c t.p t.p
def RG := t.c t.G t.H - t.γ • t.k t.H + t.c t.G t.d + t.A • t.k t.G + t.c t.G t.G
def RE := t.A • t.k t.e + t.S t.u t.e + t.c t.G t.e + t.c t.e t.e
def RD := t.A • t.k t.d + t.c t.u t.d + t.c t.d t.H

/-- All sixteen ordered products of the four deviations. Only the two terms
explicitly retained at the end disappear by support. -/
theorem expand :
    t.R = t.P₀ + t.P₁ + t.β • t.ρ + t.β^2 • t.U₂ + t.RG + t.RD + t.RE +
      t.c t.u t.G + t.c t.e t.G := by
  simp only [R, Δ, D, S, ρ, U₂, RG, RD, RE, u, H, A, α, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- Terms originating in the gap and excess measures before the positive
excess integral is added. -/
def Gmain := t.r₂ t.hat - t.l t.hat - t.α * t.w₂ t.G - t.β * t.N t.p t.hat -
  t.γ * t.q t.H - t.N t.G t.G / 2
def GD := -t.N t.d t.G + t.γ * t.w₂ t.d
def Gg := t.g t.RG - t.γ * t.β * t.Y (t.k t.d)
def Ew := t.r t.e + t.A * t.q t.e - t.β * t.N t.π t.e - t.N t.hat t.e -
  t.N t.d t.e - t.N t.e t.e / 2
def excess := t.Ew + t.g t.RE

/-- Left and right sides of the calculation involving KW. -/
def direct := t.r t.ν - t.N t.ν t.ν / 2 + t.α * t.q t.h + t.A * t.q t.Δ
def collected :=
  t.r₂ t.D + t.β * (t.r t.o + t.q t.h - t.l t.p) +
  t.β^2 * (-t.N t.π t.π / 2 + t.q t.p) +
  t.β * (-t.w₂ t.d - t.N t.p t.d) - t.l t.d - t.N t.d t.d / 2 +
  t.Gmain + t.GD + t.Ew

theorem polar (x y : X) :
    t.N (x+y) (x+y) = t.N x x + 2*t.N x y + t.N y y := by
  simp only [map_add, LinearMap.add_apply]
  rw [t.symm y x]
  ring

theorem diagonal :
    t.N t.ν t.ν = t.β^2 * t.N t.π t.π +
    2*t.β*(t.N t.o t.G + t.N t.p t.hat + t.N t.o t.d + t.N t.p t.d + t.N t.π t.e) +
    t.N t.G t.G - 2*t.γ*t.N t.o t.G + 2*(t.N t.d t.G - t.γ*t.N t.o t.d) +
    2*t.N t.hat t.e + t.N t.d t.d + 2*t.N t.d t.e + t.N t.e t.e := by
  have hh : t.N t.hat t.hat = t.N t.G t.G - 2*t.γ*t.N t.o t.G := by
    simp only [hat, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      t.atZero]
    rw [t.symm t.G t.o]
    ring
  have ph : t.N t.π t.hat = t.N t.o t.G + t.N t.p t.hat := by
    rw [π, map_add, LinearMap.add_apply]
    have eq : t.N t.o t.hat = t.N t.o t.G := by
      simp only [hat,map_sub,map_smul, t.atZero, smul_zero, sub_zero]
    rw [eq]
  have dh : t.N t.hat t.d = t.N t.d t.G - t.γ*t.N t.o t.d := by
    rw [hat,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,t.symm t.G t.d]
  have pd : t.N t.π t.d = t.N t.o t.d + t.N t.p t.d := by rw [π,map_add,LinearMap.add_apply]
  rw [ν, t.polar, t.polar, t.polar]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hh, ph, dh, pd]
  ring

theorem collect_w : t.direct = t.collected := by
  rw [direct, t.diagonal]
  simp only [collected, Gmain, GD, Ew, w₂, ν, Δ, D, A, α, H, π, hat,
    t.first, map_add, map_smul, map_sub, smul_eq_mul, t.qZero, t.atZero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  ring

def Rd₁ := t.a • t.k t.d + t.S t.h t.d
def Rd₂ := t.k t.d + t.S t.p t.d

theorem split_RD :
    t.RD = t.Rd₁ + t.β • t.Rd₂ - t.γ • t.k t.d + t.c t.d t.d := by
  simp only [RD, Rd₁, Rd₂, S, H, u, A, α, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]
  module

def Lrho := t.β * t.L t.ρ + t.β^2 * t.L t.U₂
def KYD := t.β^2 * t.Y t.Rd₂

theorem collect_g (h₁ : t.g (t.c t.u t.G) = 0) (h₂ : t.g (t.c t.e t.G) = 0) :
    t.g t.R =
    t.L t.P₀ + t.L t.P₁ + t.β * t.Y (t.P₀+t.P₁) + t.Lrho +
    t.β^2 * (t.Y t.ρ + t.β * t.Y t.U₂) +
    t.Gg + t.L t.RD + t.β * t.Y t.Rd₁ + t.KYD + t.β * t.Y (t.c t.d t.d) +
    t.g t.RE := by
  rw [t.expand, map_add, h₂, add_zero, map_add, h₁, add_zero]
  have e : t.g t.RD =
      t.L t.RD + t.β * (t.Y t.Rd₁ + t.β * t.Y t.Rd₂ - t.γ * t.Y (t.k t.d) + t.Y (t.c t.d t.d)) := by
    rw [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t.split_RD]
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
  simp only [Gg, KYD, Lrho, map_add, map_smul, smul_eq_mul, e]
  simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The responses b0 and psi are paired because their split uses the
adjoint equation. The quantities below are written before moving the
smoothing convolutions between the two arguments of a pairing. -/
def ell := -t.l t.d + t.L t.P₀
def A₁ := t.β * (t.r t.o + t.q t.h - t.l t.p + t.Y (t.P₀+t.P₁))
def B₂ := t.β^2 * (-t.N t.π t.π / 2 + t.q t.p + t.Y t.ρ + t.β * t.Y t.U₂)
def Q := -t.N t.d t.d / 2 + t.L t.RD + t.β * t.Y (t.c t.d t.d)
def response := t.β * (-t.w₂ t.d - t.N t.p t.d + t.Y t.Rd₁)

def cluster (tw kk b₀ psi : ℝ) :=
  tw + kk + t.r₂ t.D + b₀ + psi + t.ell + t.L t.P₁ + t.A₁ + t.B₂ + t.Lrho + t.KYD + t.Q

def gap := t.Gmain + t.GD + t.Gg

theorem collect (tw kk J₂ b₀ psi : ℝ) (hr : b₀ + psi = t.response)
    (h₁ : t.g (t.c t.u t.G) = 0) (h₂ : t.g (t.c t.e t.G) = 0) :
    tw + kk + J₂ + t.direct + t.g t.R =
      t.cluster tw kk b₀ psi + t.gap + J₂ + t.excess := by
  rw [t.collect_w, t.collect_g h₁ h₂, cluster, gap, excess, A₁, B₂, Q, ell, collected]
  rw [response] at hr
  linear_combination -hr

/-- Cancellation of the dependence on k in the excess coefficient. -/
def payment := t.A * (t.w₂ t.e - t.g (t.k t.e))
def C := t.r t.e + t.a * t.N t.o t.e - t.β * (t.N t.p t.e - t.Y (t.S t.h t.e)) +
  t.β^2 * t.Y (t.S t.p t.e)
def Cf := -t.N t.d t.e + t.β * t.Y (t.S t.d t.e) + t.L (t.S t.u t.e)
def CG := t.g (t.c t.G t.e) - t.N t.G t.e

theorem cancel :
    t.excess + t.payment = t.C + t.Cf + t.CG - t.N t.e t.e / 2 + t.g (t.c t.e t.e) := by
  have su : t.S t.u t.e = t.S t.h t.e + t.β • t.S t.p t.e + t.S t.d t.e := by
    simp only [S, u, H, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    module
  simp only [excess, payment, C, Cf, CG, Ew, RE, w₂, A, α, π, hat, g, su, map_add, map_sub,
    map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The inputs to the three steps at the beginning of Appendix D. -/
def ref := t.a • t.o + t.h
def bar := t.A • t.o + (t.h + t.Δ)
def w := t.N t.o

theorem deviation : t.bar = t.ref + t.ν := by
  unfold bar ref ν A α Δ D hat π
  module

variable (neg : X →ₗ[ℝ] X) (I σ kk : X)

/-- `I` is the Lebesgue baseline, `σ` is the reference excess density,
and `kk` is the self-convolution of the cluster difference law. -/
def residual := t.c (t.h+t.Δ) (t.h+t.Δ) + t.A • t.k (t.h+t.Δ+neg (t.h+t.Δ)) +
  t.A^2 • kk - t.k I
def correction := -(I-t.k I) - σ + (t.A^2-t.a^2) • t.o - t.A^2 • kk +
  t.A • (t.h+t.Δ+neg (t.h+t.Δ) - t.k (t.h+t.Δ+neg (t.h+t.Δ)))
def TW := -t.q (I - t.a • (t.h+neg t.h)) / 2 - t.w σ / 2
def KK := -(t.A^2) * t.w kk / 2

theorem condensation (h₀ : ∀ x, t.c t.o x = x) (hneg : ∀ x, t.c x t.o = neg x)
    (hi : I = t.a • (t.h + neg t.h) + t.c t.h t.h - σ) :
    t.c t.bar t.bar - t.c t.ref t.ref = t.residual neg I kk + t.correction neg I σ kk := by
  simp only [bar, ref, residual, correction, hi, map_add, map_smul, LinearMap.add_apply,
     LinearMap.smul_apply, h₀, hneg]
  module

theorem correction_w (hq : ∀ z, t.w z - t.w (t.k z) = t.q z)
    (he : ∀ z, t.q (neg z) = t.q z) :
    t.w (t.correction neg I σ kk) / 2 =
      t.TW neg I σ + t.KK kk + t.α * t.q t.h + t.A * t.q t.Δ := by
  have hh : t.w t.o = 0 := t.atZero
  have e : ∀ z, t.w (z - t.k z) = t.q z := by intro z; rw [map_sub, hq]
  rw [correction, map_add, map_smul, e, map_sub, map_add, map_sub, map_neg, e]
  simp only [TW, KK, A, map_add, map_smul, map_sub, smul_eq_mul, hh, he]
  ring

theorem residual_g (hi : I = t.a • (t.h+neg t.h) + t.c t.h t.h - σ)
    (hp₀ : t.P₀ = t.c t.h t.h - t.k (t.c t.h t.h))
    (hp₁ : t.P₁ = t.k σ + t.A^2 • kk)
    (hn : t.g (t.k (neg t.h)) = 0) (hd : t.g (t.k (neg t.Δ)) = 0) :
    t.g (t.residual neg I kk) = t.g t.R := by
  simp only [residual, R, S, hp₀, hp₁, hi, A, map_add, map_smul, map_sub,
    LinearMap.add_apply, hn, hd, smul_eq_mul]
  ring

/-- Algebraic identity for every choice of linear pairings with the stated
support cancellations and adjoint relations. The left side is E_tot.
The four summands on the right contain 12, 3, 1 and 1 groups. -/
theorem identity (J J₂ b₀ psi : ℝ)
    (h₀ : ∀ x, t.c t.o x = x) (hneg : ∀ x, t.c x t.o = neg x)
    (hi : I = t.a • (t.h+neg t.h) + t.c t.h t.h - σ)
    (hp₀ : t.P₀ = t.c t.h t.h - t.k (t.c t.h t.h))
    (hp₁ : t.P₁ = t.k σ + t.A^2 • kk)
    (hq : ∀ z, t.w z - t.w (t.k z) = t.q z) (he : ∀ z, t.q (neg z) = t.q z)
    (hw : ∀ x y, t.w (t.c x y) = t.N x y)
    (hn : t.g (t.k (neg t.h)) = 0) (hd : t.g (t.k (neg t.Δ)) = 0)
    (h₁ : t.g (t.c t.u t.G) = 0) (h₂ : t.g (t.c t.e t.G) = 0)
    (hr : b₀ + psi = t.response) (hJ : J = t.r t.ν + t.N t.ref t.ν) :
    J + J₂ - t.w (t.residual neg I kk) / 2 + t.g (t.residual neg I kk) =
      t.cluster (t.TW neg I σ) (t.KK kk) b₀ psi + t.gap + J₂ + t.excess := by
  have e := congrArg t.w (t.condensation neg I σ kk h₀ hneg hi)
  rw [map_sub, map_add, hw, hw, t.deviation, t.polar] at e
  rw [t.residual_g neg I σ kk hi hp₀ hp₁ hn hd, ← t.collect _ _ _ _ _ hr h₁ h₂, direct]
  linarith only [e, hJ, t.correction_w neg I σ kk hq he]

/-- Exact bookkeeping for the mass term. -/
theorem mass_term (m z v : ℝ) :
    (v+z)^2 / (2*m) = v^2 / (2*m) + z/m*v + z^2 / (2*m) := by
  by_cases hm : m = 0
  · simp [hm]
  field_simp
  ring

/-- The gap form with K in place of K₂, as used for the estimates. -/
def gapForm :=
  t.r t.hat - t.α * t.N t.o t.G + t.A * t.q t.G - t.β * t.N t.p t.hat -
  t.γ * t.q t.H + t.GD + t.Gg - t.N t.G t.G / 2

theorem gap_eq : t.gapForm = t.gap := by
  have e : t.q t.hat = t.q t.G := by simp [hat,t.qZero]
  rw [gapForm, t.first, e, gap, Gmain, w₂, A]
  ring

def excessForm := t.C + t.Cf + t.CG - t.N t.e t.e / 2 + t.g (t.c t.e t.e)

/-- A list of linear identities applying to the signed measure model. `P` is the
integral of the averaged multiplier against the slack. `Dpaid` is the integral
against the scaled excess. The last three fields specify the values at which
the cluster, gap and excess estimates must be applied. -/
structure Realizes (J m z P Dpaid B G E : ℝ) (v b₀ psi : ℝ) : Prop where
  left : ∀ x, t.c t.o x = x
  right : ∀ x, t.c x t.o = neg x
  reference : I = t.a • (t.h+neg t.h) + t.c t.h t.h - σ
  firstPart : t.P₀ = t.c t.h t.h - t.k (t.c t.h t.h)
  secondPart : t.P₁ = t.k σ + t.A^2 • kk
  difference : ∀ x, t.w x - t.w (t.k x) = t.q x
  even : ∀ x, t.q (neg x) = t.q x
  pair : ∀ x y, t.w (t.c x y) = t.N x y
  drop_h : t.g (t.k (neg t.h)) = 0
  drop_delta : t.g (t.k (neg t.Δ)) = 0
  drop_u : t.g (t.c t.u t.G) = 0
  drop_e : t.g (t.c t.e t.G) = 0
  adjoint : b₀ + psi = t.response
  derivative : J = t.r t.ν + t.N t.ref t.ν
  mass : J = v + z
  full : P = t.w (t.residual neg I kk) - 2*t.g (t.residual neg I kk)
  paid : Dpaid = t.payment
  cluster_value : B = t.cluster (t.TW neg I σ) (t.KK kk) b₀ psi + v^2/(2*m)
  gap_value : G = t.gapForm
  excess_value : E = t.excessForm + z/m*v

end Terms

/-- Existence of a linear model with the stated scalar entries. The model
in the paper consists of compactly supported signed measures. -/
def Decomposition (a α γ J m z P Dpaid B G E : ℝ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
    (t : Terms X) (neg : X →ₗ[ℝ] X) (I σ kk : X) (v b₀ psi : ℝ),
      t.a = a ∧ t.β = α ∧ t.γ = γ ∧ t.Realizes neg I σ kk J m z P Dpaid B G E v b₀ psi

theorem assemble {a α γ J m z P Dpaid B G E : ℝ}
    (model : Decomposition a α γ J m z P Dpaid B G E) :
    B + G + E + z^2/(2*m) = J + J^2/(2*m) - P/2 + Dpaid := by
  obtain ⟨X,grp,modX,t,neg,I,σ,kk,v,b₀,psi,_,_,_,H⟩ := model
  have e := t.identity neg I σ kk J (J^2/(2*m)) b₀ psi H.left H.right H.reference
    H.firstPart H.secondPart H.difference H.even H.pair H.drop_h H.drop_delta
    H.drop_u H.drop_e H.adjoint H.derivative
  have x : t.excessForm = t.excess + t.payment := t.cancel.symm
  have q : J^2/(2*m) = v^2/(2*m) + z/m*v + z^2/(2*m) := by
    rw [H.mass]
    exact Terms.mass_term m z v
  rw [H.cluster_value,H.gap_value,H.excess_value,H.full,H.paid,t.gap_eq,x]
  linarith only [e,q]

end Ruler170.Identity
end
