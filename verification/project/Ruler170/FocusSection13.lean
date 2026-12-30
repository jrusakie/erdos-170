module

public import Ruler170.FocusRunS13P000

/-! Recubrimiento de la rama 13 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section13

public theorem paidS13 : Closed S13P000.start :=
  Closed.back S13P000.run
  S13P000.paid

end Ruler170.Focus.Lite.Path.Section13
#print axioms Ruler170.Focus.Lite.Path.Section13.paidS13
