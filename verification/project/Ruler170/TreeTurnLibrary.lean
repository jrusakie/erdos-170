module

public import Ruler170.TreeTurnProof9
public import Ruler170.TreeTurnToneRest

/-! All quarter-tone columns required by the remaining branches. -/

@[expose] public section
namespace Ruler170.Branches.Trees.Turn

def library : Registry :=
  (((((((((((((((((((table9.put ok2).put ok5).put ok7).put ok11).put ok12).put ok19).put ok20).put ok23).put ok24).put ok25).put ok26).put ok28).put ok29).put ok30).put ok31).put ok32).put ok33).put ok35).put ok36)

theorem shared : ready library.read := library.valid

end Ruler170.Branches.Trees.Turn
#print axioms Ruler170.Branches.Trees.Turn.shared
