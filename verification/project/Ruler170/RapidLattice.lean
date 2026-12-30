module

public import Ruler170.RapidLengths
public import Ruler170.RapidReflected

/-!
# Common lattice for the moving endpoint

The bound is on the integer weights in J x = i + j s and on the stored
polynomial length plus two. It allows artificial knots outside the support.
-/

@[expose] public section
namespace Ruler170.Rapid.Construct.Footprint
open Exact PolynomialTrial

def Site (s : ℚ) (J k : ℕ) (x : ℚ) : Prop :=
  ∃ i j : ℤ, i.natAbs ≤ k ∧ j.natAbs ≤ k ∧ (J:ℚ)*x = i+(j:ℚ)*s

def Fits (s : ℚ) (J k : ℕ) (f : Curve) : Prop :=
  ∀ c ∈ f, Site s J k c.cut.x ∧ span c.p + 2 ≤ k

variable {s x y : ℚ} {J k l : ℕ} {f g : Curve}

theorem Site.mono (h : Site s J k x) (le : k ≤ l) : Site s J l x := by
  obtain ⟨i,j,a,b,e⟩ := h
  exact ⟨i,j,a.trans le,b.trans le,e⟩

theorem Site.sub (a : Site s J k x) (b : Site s J l y) : Site s J (k+l) (x-y) := by
  obtain ⟨i,j,p,q,h⟩ := a
  obtain ⟨u,v,r,t,e⟩ := b
  refine ⟨i-u,j-v,by omega,by omega,?_⟩
  rw [mul_sub,h,e]
  push_cast
  ring

theorem Site.neg (a : Site s J k x) : Site s J k (-x) := by
  obtain ⟨i,j,p,q,h⟩ := a
  refine ⟨-i,-j,by omega,by omega,?_⟩
  rw [mul_neg,h]
  push_cast
  ring

theorem Site.meet {a b : Cut} (u : Site s J k a.x) (v : Site s J k b.x) :
    Site s J k (Exact.meet a b).x := by
  rw [Exact.meet]
  split
  · exact v
  split
  · exact u
  exact u

theorem Fits.nil : Fits s J k [] := by simp [Fits]

theorem Fits.cons {c : Gate} : Fits s J k (c::f) ↔
    (Site s J k c.cut.x ∧ span c.p + 2 ≤ k) ∧ Fits s J k f := by
  simp only [Fits,List.forall_mem_cons]

theorem Fits.mono (h : Fits s J k f) (le : k ≤ l) : Fits s J l f :=
  fun i a ↦ ⟨(h i a).1.mono le,(h i a).2.trans le⟩

theorem Fits.append (h : Fits s J k f) (v : Fits s J k g) : Fits s J k (f++g) :=
  fun i a ↦ (List.mem_append.mp a).elim (h i) (v i)

theorem Fits.scale (h : Fits s J k f) (a : ℚ) : Fits s J k (Curve.scale a f) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  simpa only [Gate.coeff,span_scale] using h j hj

theorem Fits.after (h : Fits s J k f) {c : Cut} (u : Site s J k c.x) :
    Fits s J k (Curve.after c f) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact ⟨(h j hj).1.meet u,(h j hj).2⟩

theorem Fits.strip (h : Fits s J k f) (a : Site s J k x) (b : Site s J k y) :
    Fits s J k (Curve.strip x y f) :=
  (h.after (c:=⟨x,true⟩) a).append ((h.after (c:=⟨y,false⟩) b).scale _)

theorem Fits.merge (h : Fits s J k f) {c : Gate}
    (a : Site s J k c.cut.x ∧ span c.p + 2 ≤ k) : Fits s J k (Curve.merge c f) := by
  induction f with
  | nil => exact cons.mpr ⟨a,nil⟩
  | cons j f ih =>
    obtain ⟨⟨v,d⟩,r⟩ := cons.mp h
    rw [Curve.merge]
    split
    · refine cons.mpr ⟨⟨v,?_⟩,r⟩
      change span (c.p+j.p) + 2 ≤ k
      rw [span_add]
      have e := a.2
      omega
    exact cons.mpr ⟨⟨v,d⟩,ih r⟩

theorem Fits.pack (h : Fits s J k f) : Fits s J k f.pack := by
  induction f with
  | nil => exact nil
  | cons c f ih =>
    obtain ⟨a,b⟩ := cons.mp h
    exact (ih b).merge a

theorem Fits.cross (a : Fits s J k f) (b : Fits s J l g) :
    Fits s J (k+l) (f.cross g) := by
  apply Fits.pack
  intro z hz
  obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp t
  obtain ⟨u,p⟩ := a i hi
  obtain ⟨v,q⟩ := b j hj
  refine ⟨?_,?_⟩
  · rw [add_comm]
    exact v.sub u
  have H := pair_size i j
  omega

theorem span_minus (p : Poly) : span (minusArg p) = span p := by
  induction p <;> simp [minusArg, *]

theorem Fits.flip (a : Fits s J k f) : Fits s J k (flipCurve f) := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  obtain ⟨u,v⟩ := a j hj
  refine ⟨u.neg,?_⟩
  simpa only [otherGate,span_neg,span_minus] using v

theorem Fits.collect {n : ℕ} {p : Fin n → Curve}
    (a : ∀ i, Fits s J k (p i)) : Fits s J k (Curve.collect p) := by
  induction n with
  | zero => exact nil
  | succ n ih =>
    rw [Curve.collect]
    exact (a 0).append (ih (fun i ↦ a i.succ))

end Ruler170.Rapid.Construct.Footprint
#print axioms Ruler170.Rapid.Construct.Footprint.Fits.cross
#print axioms Ruler170.Rapid.Construct.Footprint.Fits.pack
