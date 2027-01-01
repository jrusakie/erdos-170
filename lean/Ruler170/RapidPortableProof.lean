module

public import Ruler170.RapidPortableCharts

/-! Equivalencia para cualquier lista de entrada, incluidos los rechazos.
La verificación de los residuos se preserva al transportar cada gráfico. -/

@[expose] public section
namespace Ruler170.Portable

namespace Codec

theorem read_up (l : List ℤ) :
    (read l).map Offer.up = Rapid.Codec.read l := by
  rcases l with _|⟨d,_|⟨m,_|⟨a,_|⟨s,_|⟨z,_|⟨r,t⟩⟩⟩⟩⟩⟩ <;> try rfl
  rw [read,Rapid.Codec.read,readSheet_eq]
  split
  · rfl
  cases h : Rapid.Codec.readSheet t with
  | none => rfl
  | some x =>
    rcases x with ⟨g,u⟩
    have B {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl
    simp only [B]
    cases j : Rapid.Codec.readSheet u with
    | none => rfl
    | some y =>
      rcases y with ⟨q,v⟩
      simp only [B]
      split
      · exact congrArg some (offer_up _ _ _ _ _ _ _ _)
      · rfl

theorem decode_up (s : String) :
    (decode s).map Offer.up = Rapid.Codec.decode s := by
  unfold decode Rapid.Codec.decode
  cases (s.splitToList (· == ' ')).mapM String.toInt? with
  | none => rfl
  | some l => exact read_up l

theorem equivalent (n : ℕ) (s : String) : evaluate n s = Rapid.Codec.evaluate n s := by
  rw [evaluate,Rapid.Codec.evaluate,← decode_up]
  split
  · rfl
  cases decode s with
  | none => rfl
  | some p => exact verify_up n p

theorem returned {n : ℕ} {s : String} {y : ℚ} (h : evaluate n s = some y) :
    0 < (y.den:ℤ) ∧ |(y.num:ℝ)/y.den-Exact.Short.answer| < (1/2:ℝ)^n :=
  Rapid.Codec.returned ((equivalent n s).symm.trans h)

end Codec
end Ruler170.Portable
#check @Ruler170.Portable.Codec.equivalent
#print axioms Ruler170.Portable.Codec.equivalent
#print axioms Ruler170.Portable.Codec.returned
