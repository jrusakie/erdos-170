module

public import Profiles.Fibres
public import Profiles.Folding
public import Profiles.Finishing
public import Profiles.Windows

/-!
# Transport to the original ruler, with physical coordinates x/N

There are N+1 sites. Dividing by N rather than N+1 to locate a point
does not move the point out of its closed original cell.
-/
@[expose] public section
open Finset
namespace SparseRulers.Profiles
open Cylinder

noncomputable def eval (N : ℕ) (A : Finset ℕ) (f : Test) : ℝ :=
  (∑ x ∈ A, f.fn (x/(N:ℝ)))/Real.sqrt (N+1)

theorem one_eval (N : ℕ) (A : Finset ℕ) :
    eval N A one = A.card/Real.sqrt (N+1) := by
  simp [eval,one]

theorem close_mark {N n l x : ℕ} (hN : 0 < N) (hn : 0 < n) (hl : 0 < l)
    (he : N+1=n*l) (hx : x ≤ N) :
    x/l < n ∧ |((x/l:ℕ):ℝ)/n - (x:ℝ)/N| ≤ 1/n := by
  have hidx : x/l < n := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  refine ⟨hidx,?_⟩
  let i := x/l
  have hi : i+1 ≤ n := hidx
  have h₁ : i*l ≤ x := Nat.div_mul_le_self x l
  have h₂ : x+1 ≤ (i+1)*l := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have hlo : i*N ≤ x*n := calc
    _ ≤ i*(N+1) := by gcongr; omega
    _ = i*l*n := by rw [he]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁
  have hhi : x*n ≤ (i+1)*N := by
    have hu : (x+1)*n ≤ (i+1)*(N+1) :=
      (Nat.mul_le_mul_right _ h₂).trans_eq (by rw [he];ring)
    nlinarith only [hu,hi]
  have H1 : (i:ℝ)*N ≤ (x:ℝ)*n := by exact_mod_cast hlo
  have H2 : (x:ℝ)*n ≤ ((i:ℝ)+1)*N := by exact_mod_cast hhi
  have hh : (i:ℝ)/n ≤ (x:ℝ)/N := (div_le_div_iff₀ (by positivity) (by positivity)).mpr H1
  have ha : (x:ℝ)/N ≤ (i:ℝ)/n + 1/n := by
    rw [←add_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr H2
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  change -((i:ℝ)/n - (x:ℝ)/N) ≤ 1/n
  linarith

theorem retained {N n q : ℕ} {A B : Finset ℕ} {η σ : ℝ}
    (hN : 0 < N) (hn : 0 < n) (hη : 1/(n:ℝ) < η)
    (hA : IsRuler N A) (hr : Retains (N+1) A n q B)
    (f : Test) (hf : Stable f σ η) :
    (∑ i ∈ B, grid n f i)/Real.sqrt ((n:ℝ)*q) ≤ eval N A f + σ * eval N A one := by
  obtain ⟨l,hl,he,hkeep⟩ := hr
  have e := hkeep (grid n f) (fun _ ↦ (f.bounds _).1)
  rw [Nat.cast_add,Nat.cast_one] at e
  apply e.trans
  rw [one_eval,eval,←mul_div_assoc,←add_div,mul_comm σ,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x hx ↦ ?_
  have hxN := hA.1 x hx
  obtain ⟨hi,hc⟩ := close_mark hN hn hl he hxN
  exact hf _ ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩
    _ ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hxN)⟩ (hc.trans_lt hη)

noncomputable def cap (M σ : ℝ) :=
  (1+σ)*(M+2*σ)+6*Real.sqrt (2*(σ^2+2*σ)+5*σ+2*σ)

theorem marked {n q : ℕ} [Fact q.Prime] (hn : 0 < n) (B J : Finset ℕ)
    (hB : B ⊆ range n) (hJ : J ⊆ range n)
    (edges : (d : J) → Bool × Option (ZMod q) ↪ B)
    (lengths : ∀ d i, (edges d (true,i)).val = (edges d (false,i)).val + d.val)
    {M σ : ℝ} (hσ : 0 < σ) (hm : B.card / Real.sqrt ((n:ℝ)*q) ≤ M+σ)
    (he : 1-J.card/(n:ℝ) + (q+1)/((q:ℝ)*(q-1)) + (q+1)/(q:ℝ)^3 ≤ σ^2+2*σ)
    (hbig : 5/(n:ℝ) ≤ σ) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, Retains (N+1) A n q B ∧ IsRuler N A ∧
      eval N A one ≤ cap M σ := by
  obtain ⟨t,C,hc,keep,cost,loss⟩ := Projection.tracked_matchings hn B J hB hJ edges lengths
  obtain ⟨S,hS,hL,hs,hl⟩ := tracked_vector C σ hσ keep
  obtain ⟨N,hN,A,hr,hA,hcard⟩ := repair_track S hσ L hS
  refine ⟨N,hN,A,hr,hA,?_⟩
  rw [one_eval,div_le_iff₀ (by positivity)]
  apply hcard.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold cap
  have hm' : S.mass ≤ M+2*σ := by linarith only [hs,cost,hm]
  have hlen : 1/(S.length:ℝ) ≤ 1/(C.length:ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast C.pos) (by exact_mod_cast hL)
  have hh : 2*S.loss + 1/S.length ≤ 2*(σ^2+2*σ)+5*σ+2*σ := by
    rw [←hc] at hbig he
    rw [←hc] at loss
    simp only [div_eq_mul_inv] at hbig hlen hl ⊢
    linarith only [loss,he,hl,hlen,hbig,hσ]
  exact add_le_add (mul_le_mul_of_nonneg_left hm' (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (by norm_num))

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.marked
