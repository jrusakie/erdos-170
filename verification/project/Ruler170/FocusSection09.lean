module

public import Ruler170.FocusRunS09P000
public import Ruler170.FocusRunS09P001
public import Ruler170.FocusRunS09P002
public import Ruler170.FocusRunS09P003

/-! Recubrimiento de la rama 9 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section09

public theorem paidS09 : Closed S09P000.start :=
  Closed.back (Journey.trans (Journey.trans S09P000.run S09P001.run) (Journey.trans S09P002.run S09P003.run))
  S09P003.paid

end Ruler170.Focus.Lite.Path.Section09
#print axioms Ruler170.Focus.Lite.Path.Section09.paidS09
