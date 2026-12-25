theorem Ruler170.Example.packedLeft :
  Eq
    (Ruler170.Packed.ok (OfNat.ofNat 8) Ruler170.Example.target
      (HAdd.hAdd Ruler170.Example.C (HMul.hMul Ruler170.Example.atom Ruler170.Example.X))) Bool.true :=
  _

theorem Ruler170.Example.packedRight :
  Eq
    (Ruler170.Packed.ok (OfNat.ofNat 8) Ruler170.Example.target
      (HAdd.hAdd (HDiv.hDiv Ruler170.Example.C Ruler170.Packed.B) (HMul.hMul Ruler170.Example.atom Ruler170.Example.X))) Bool.true :=
  _

axiom propext {a b : Prop} : Iff a b → Eq a b

