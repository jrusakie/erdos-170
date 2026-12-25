theorem Ruler170.Arithmetic.bit_eq (T x : Nat) : Eq (Ruler170.Arithmetic.bit T x) (ite (LE.le x T) (OfNat.ofNat 1) (OfNat.ofNat 0)) := _

theorem Erdos170.trivial_ruler_is_perfect (N : Nat) : Membership.mem (Erdos170.PerfectRulersLengthN N) (Erdos170.TrivialRuler N) := _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

