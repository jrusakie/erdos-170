module

public import Ruler170.FocusRunMain0
public import Ruler170.FocusRunMain1
public import Ruler170.FocusRunMain2
public import Ruler170.FocusRunMain3

/-! Las 414 contracciones compartidas. -/

namespace Ruler170.Focus.Lite.Path

public theorem trunk : Journey initPage Main3.stop :=
  (Main0.run.trans Main1.run).trans (Main2.run.trans Main3.run)

end Ruler170.Focus.Lite.Path
#check Ruler170.Focus.Lite.Path.trunk
#print axioms Ruler170.Focus.Lite.Path.trunk
