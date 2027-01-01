module

public import Ruler170.FocusFlow

/-! Datos de partida. En los tonos 9 y 15 se dan los extremos del sector.
Para todos los tonos se comprueba la cota superior de potencia. -/

@[expose] public section
namespace Ruler170.Focus.Lite

def initRadii : Nat := gramDigits% 12 48 0 "60bbedd49a43045ee43856e14486b656c6c64248d39e5a312eb57e971dbf43b5f53708e03bf10327397e35e81299a8674271a187c218393b924f23db39cc3fa8fbd440db5d0a0ff5383203ef9de93c45fd063d243f1e66dae6e938374930cb373dcb8ebb32cb3d6b28e5c42c3abdc4fc15af3d7698f751f33ab480fbe6b13d7d4066dfd93aaf85fafa1d3d8057941b7f3aadd47174083d80a329aa763aaec579be2c3d7ea6d30c523ab1e5a2e14e3d7abf95102a3ab6e0e221623d75326b2e5e3abd771c9f153d6e34d356ce3ac5754a37983d65f20580263aceb130961c3d5c8e4036cf3ad906a6139f3d5228ee460f3ae455c4ab963d46de14cbc43af081b4f40c3d3ac74b61393afd6fdc1d4a3d2dfc66692c3b0b074c12b33d2093ecb1223b193060b9ea3d12a368a7313b27d47c8ced3d043f9fe39e3b36dddb55ab3cf57cb84ac93b463774ba603ce66e4fcb753b55ccea32763cd7278a416f3b658a7d41db3cc7bb18052f3b755d0bb7413cb83b3702933b85321043ae3ca8b9afb7c23b94f7a62e6f3c9947cf28283ba49c8f36043c89f65e92983bb4103ae73b3c7ad5998ddd3bc342cedd023c6bf5230e913bd2252f7ab53c5d63f9c15a3be0a908ca2b3c4f306c12633beec0d738b73c41680c2d153bfc5feffc803c3417a4341f"

def initHigh (i : Nat) : Int :=
  if i = 0 then 2*R else Packet.point initRadii (i-1)

def initRays (i : Nat) : Vec × Vec :=
  if i = 9 then (⟨96736004796509,-25340587522979⟩,⟨85574838035907,51739222018971⟩)
  else if i = 15 then (⟨99971846991613,2372721872749⟩,⟨4704930551214,99889256822284⟩)
  else (⟨0,0⟩,⟨0,0⟩)

def initNotes : List Fact :=
  [⟨.low 320,55000000000000⟩,⟨.low 400,58000000000000⟩,
   ⟨.up 0 400,-65500000000000⟩,⟨.up 400 640,-6000000000000⟩]

def initPage : Page :=
  ⟨fun i ↦ ⟨0,initHigh i,(initRays i).1,(initRays i).2⟩,initNotes⟩

theorem init_outer :
    (List.range 81).all (fun k ↦ outer (atCol k) (-43677663780210) (initHigh k)) = true := by
  decide +kernel

end Ruler170.Focus.Lite
#print axioms Ruler170.Focus.Lite.init_outer
