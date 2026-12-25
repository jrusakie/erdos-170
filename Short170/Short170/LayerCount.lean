module

public import Short170.Binning

/-! # Simultaneous integer lower bounds on all window correlations -/
@[expose] public section
open Finset AutocorrRulers.CarryFolding
namespace Ruler170.FiniteBound

def window (s N t : ℕ) (A : Finset ℕ) (i : ℕ) :=
  A.filter fun x ↦ bucket s N x ≤ i ∧ i < bucket s N x+t

def weight (s N t : ℕ) (A : Finset ℕ) (i : Fin (s+t)) :=
  (window s N t A i).card

theorem budget (s N t : ℕ) (A : Finset ℕ) :
    ∑ i, weight s N t A i ≤ t*A.card := by
  let p (x i : ℕ) := bucket s N x ≤ i ∧ i < bucket s N x+t
  have one (x : ℕ) : ∑ i : Fin (s+t), (if p x i then 1 else 0 : ℕ) ≤ t := by
    rw [sum_boole]
    apply (card_le_card_of_injOn (t:=range t) (fun i ↦ i.val-bucket s N x) ?_ ?_).trans_eq
      (card_range t)
    · intro i hi
      obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
      exact mem_range.mpr (show i.val-bucket s N x < t by omega)
    · intro i hi j hj e
      have ha := (mem_filter.mp hi).2.1
      have hb := (mem_filter.mp hj).2.1
      apply Fin.ext
      change i.val-_ = j.val-_ at e
      omega
  calc
    _ = ∑ i : Fin (s+t), ∑ x ∈ A, (if p x i then 1 else 0 : ℕ) := by
      simp only [weight,window,sum_boole,p,Nat.cast_id]
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_sum (s:=A) fun x _ ↦ one x).trans_eq
      simp [mul_comm]

/-- At each layer use all 2u q signed lags, including zero when present.
An image recovers u as the larger of the two offsets inside the windows. -/
theorem layers {s N t d : ℕ} {A : Finset ℕ} (hs : 0 < s) (hN : 0 < N)
    (hA : IsCompleteRestrictedRuler N A) (hd : d+t ≤ s+1) :
    t*(t-1)*(N/s) ≤ lag (weight s N t A) d := by
  let D := (u : Fin t) × Fin (2*u.val*(N/s))
  let T := (i : Fin (s+t-d)) ×
    (↥(window s N t A i.val) × ↥(window s N t A (i.val+d)))
  have choose_pair (p : D) : ∃ x ∈ A, ∃ y ∈ A,
      (y:ℤ)-x=offset s N d p.1 p.2 ∧
      bucket s N y ≤ bucket s N x + d + p.1.val ∧
      bucket s N x + d ≤ bucket s N y + p.1.val :=
    snapped hs hN hA (by have := p.1.isLt; omega) p.2.isLt
  choose x hx y hy hoff hlo hhi using choose_pair
  let idx (p : D) := min (bucket s N (x p)+p.1.val) (bucket s N (y p)+p.1.val-d)
  have both (p : D) :
      idx p < s+t-d ∧ x p ∈ window s N t A (idx p) ∧ y p ∈ window s N t A (idx p+d) := by
    have hu := p.1.isLt
    have ha := bucket_le (s:=s) (hA.1 _ (hy p))
    have hb := hlo p
    have hc := hhi p
    refine ⟨?_,mem_filter.mpr ⟨hx p,?_⟩,mem_filter.mpr ⟨hy p,?_⟩⟩ <;>
      dsimp only [idx] <;> omega
  let f (p : D) : T := ⟨⟨idx p,(both p).1⟩,
    ⟨x p,(both p).2.1⟩,⟨y p,(both p).2.2⟩⟩
  have inj : Function.Injective f := by
    intro p z e
    have ex : x p=x z := congrArg (fun l : T ↦ l.2.1.val) e
    have ey : y p=y z := congrArg (fun l : T ↦ l.2.2.val) e
    have ei : idx p=idx z := congrArg (fun l : T ↦ l.1.val) e
    have eu : p.1.val=z.1.val := by
      have hp := hhi p
      have hz := hhi z
      unfold idx at ei
      rw [ex,ey] at ei hp
      omega
    have her := hoff p
    have hes := hoff z
    unfold offset at her hes
    rw [ex,ey,congrArg (fun a : ℕ ↦ a*(N/s)) eu] at her
    have er : p.2.val=z.2.val := by omega
    obtain ⟨u,i⟩ := p
    obtain ⟨v,j⟩ := z
    have hu : u=v := Fin.ext eu
    subst v
    exact congrArg (Sigma.mk u) (Fin.ext er)
  have card : Fintype.card D=t*(t-1)*(N/s) := by
    simp only [D,Fintype.card_sigma,Fintype.card_fin]
    have he : (∑ i : Fin t, i.val) = ∑ i ∈ range t, i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ i) t
    rw [← sum_mul,← mul_sum,he,mul_comm 2,sum_range_id_mul_two]
  rw [← card]
  apply (Fintype.card_le_of_injective f inj).trans_eq
  simp only [T,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,lag,weight]

end Ruler170.FiniteBound
