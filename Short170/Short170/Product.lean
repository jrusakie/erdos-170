module

public import Short170.Scale

/-! # A product rule and a rectangular repair at the far endpoint -/
@[expose] public section
open Finset Filter AutocorrRulers.CarryFolding
namespace Short170

/-- Each column is a translated copy of the cyclic basis. -/
def columns (b : ℕ) (A : Finset ℕ) (P : Finset (ZMod b)) :=
  (A ×ˢ P).image fun t => t.1*b+t.2.val

def repair (N p : ℕ) := range p ∪ (range (3*p)).image fun j => N-j*p

theorem top_band {N p d : ℕ} (hp : 0 < p) (hd : d ≤ N)
    (h : N-d < 3*p^2) : ∃ x ∈ repair N p, x+d ∈ repair N p := by
  let q := (N-d)/p
  let r := (N-d)%p
  have hq : q < 3*p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [sq,mul_assoc] using h)
  have he : r+p*q = N-d := Nat.mod_add_div _ _
  refine ⟨r, mem_union_left _ (mem_range.mpr (Nat.mod_lt _ hp)), mem_union_right _ ?_⟩
  exact mem_image.mpr ⟨q,mem_range.mpr hq,by rw [Nat.mul_comm q p]; omega⟩

/-- A residue determines which of two adjacent seed distances is needed. -/
theorem choose_column {s b d : ℕ} (hs : 0 < s) [NeZero b]
    {A : Finset ℕ} (ha : IsCompleteRestrictedRuler s A)
    {P : Finset (ZMod b)} (hP : ∀ z, ∃ x ∈ P, ∃ y ∈ P, x-y=z)
    (hd : d < s*b) : ∃ x ∈ columns b A P, x+d ∈ columns b A P := by
  have hb := NeZero.pos b
  let q := d/b
  have hq : q < s := (Nat.div_lt_iff_lt_mul hb).mpr hd
  have piece (j : ℕ) (hj : j ≤ s) : ∃ a ∈ A, a+j ∈ A := by
    rcases Nat.eq_zero_or_pos j with rfl|h
    · obtain ⟨x,hx,_⟩ := ha.2 1 le_rfl hs
      exact ⟨x,hx,hx⟩
    exact ha.2 j h hj
  obtain ⟨x,hx,y,hy,he⟩ := hP (d : ZMod b)
  have hr : (d : ZMod b)+y=x := (sub_eq_iff_eq_add.mp he).symm
  have hh : ∃ j ≤ s, j*b+x.val=d+y.val := by
    have hu : d%b+q*b=d := by rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
    by_cases h : (d : ZMod b).val+y.val < b
    · have h' := ZMod.val_add_of_lt h
      rw [hr,ZMod.val_natCast] at h'
      exact ⟨q,hq.le,by omega⟩
    · have h' := ZMod.val_add_val_of_le (le_of_not_gt h)
      rw [hr,ZMod.val_natCast] at h'
      exact ⟨q+1,hq,by rw [Nat.succ_mul]; omega⟩
  obtain ⟨j,hj,hg⟩ := hh
  obtain ⟨a,ha',ha''⟩ := piece j hj
  refine ⟨a*b+y.val,mem_image.mpr ⟨(a,y),mem_product.mpr ⟨ha',hy⟩,rfl⟩,?_⟩
  refine mem_image.mpr ⟨(a+j,x),mem_product.mpr ⟨ha'',hx⟩,?_⟩
  change (a+j)*b+x.val=a*b+y.val+d
  rw [Nat.add_mul]
  omega

theorem build {N p s : ℕ} (hs : 0 < s) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hsp : s ≤ p) (hl : (s+1)*p^2 ≤ N) (hu : N < (s+2)*p^2)
    {A : Finset ℕ} (ha : IsCompleteRestrictedRuler s A) (ha' : (8*A.card+1)^2 < p) :
    ∃ B : Finset ℕ, IsCompleteRestrictedRuler N B ∧ B.card ≤ (A.card+5)*p := by
  let b := p*(p-1)
  have hb : 0 < b := Nat.mul_pos hp.pos (by omega)
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨P,hP,hp'⟩ := exists_ruzsa_cyclic_basis p hp hp3
  have hsize : b+p=p^2 := by
    unfold b
    rw [sq,← Nat.mul_succ,show (p - 1).succ = p by omega]
  have fit : (s+1)*b ≤ N :=
    (Nat.mul_le_mul_left _ (show b ≤ p^2 by omega)).trans hl
  have tail : N < s*b + 3*p^2 := by
    have hh : s*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p hsp
    have he : s*b+s*p=s*p^2 := by rw [← Nat.mul_add,hsize]
    rw [Nat.add_mul] at hu
    omega
  refine ⟨columns b A P ∪ repair N p,⟨?_,?_⟩,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨⟨a,u⟩,h,rfl⟩ := mem_image.mp hx
      have h1 := Nat.mul_le_mul_right b (ha.1 a (mem_product.mp h).1)
      have h2 := ZMod.val_lt u
      rw [Nat.succ_mul] at fit
      change a*b+u.val ≤ N
      omega
    · rcases mem_union.mp hx with hx|hx
      · have := mem_range.mp hx
        have h1 := (Nat.le_mul_of_pos_left (p^2) (Nat.succ_pos s)).trans hl
        omega
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact Nat.sub_le _ _
  · intro d _ hd
    by_cases h : d < s*b
    · obtain ⟨x,hx,hy⟩ := choose_column hs ha hp' h
      exact ⟨x,mem_union_left _ hx,mem_union_left _ hy⟩
    · obtain ⟨x,hx,hy⟩ := top_band hp.pos hd (by omega)
      exact ⟨x,mem_union_right _ hx,mem_union_right _ hy⟩
  · have hi : (columns b A P).card ≤ A.card*(p+4*(p.sqrt+1)) :=
      card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_left _ hP)
    have hj : (repair N p).card ≤ p+3*p :=
      (card_union_le ..).trans (Nat.add_le_add (card_range _).le
        (card_image_le.trans_eq (card_range _)))
    apply (card_union_le ..).trans
    have ht := overhead ha'
    rw [Nat.mul_add] at hi
    rw [Nat.add_mul]
    omega

theorem all_spans {s : ℕ} (hs : 0 < s) {A : Finset ℕ} (ha : IsCompleteRestrictedRuler s A) :
    ∀ᶠ N in atTop, ∃ B : Finset ℕ, IsCompleteRestrictedRuler N B ∧
      (B.card:ℝ)/Real.sqrt N ≤ (A.card+5:ℝ)/Real.sqrt s := by
  filter_upwards [prime_scale s (s+(8*A.card+1)^2+3)] with N h
  obtain ⟨p,hp,hP,hl,hu⟩ := h
  obtain ⟨B,hB,hc⟩ := build hs hp (by omega) (by omega) hl hu ha (by omega)
  have hn : 0<N := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos _)) hl
  have hl' : s*p^2 ≤ N := (Nat.mul_le_mul_right _ (Nat.le_succ s)).trans hl
  have hx : Real.sqrt s * p ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg p), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hl')
  refine ⟨B,hB,(div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  calc
    _ ≤ ((A.card:ℝ)+5)*p*Real.sqrt s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ((A.card:ℝ)+5)*(Real.sqrt s*p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
end Short170
