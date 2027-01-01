module

public import Ruler170.FocusRunS10P000
public import Ruler170.FocusRunS10P001
public import Ruler170.FocusRunS10P002

/-! Recubrimiento de la rama 10 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section10

public theorem paidS10 : Closed S10P000.start :=
  Closed.back (Journey.trans S10P000.run (Journey.trans S10P001.run S10P002.run))
  S10P002.paid

end Ruler170.Focus.Lite.Path.Section10
#print axioms Ruler170.Focus.Lite.Path.Section10.paidS10
