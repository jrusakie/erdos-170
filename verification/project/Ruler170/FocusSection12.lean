module

public import Ruler170.FocusRunS12P000

/-! Recubrimiento de la rama 12 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section12

public theorem paidS12 : Closed S12P000.start :=
  Closed.back S12P000.run
  S12P000.paid

end Ruler170.Focus.Lite.Path.Section12
#print axioms Ruler170.Focus.Lite.Path.Section12.paidS12
