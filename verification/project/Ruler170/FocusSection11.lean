module

public import Ruler170.FocusRunS11P000

/-! Recubrimiento de la rama 11 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section11

public theorem paidS11 : Closed S11P000.start :=
  Closed.back S11P000.run
  S11P000.paid

end Ruler170.Focus.Lite.Path.Section11
#print axioms Ruler170.Focus.Lite.Path.Section11.paidS11
