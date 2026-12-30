module

public import Ruler170.FocusRunS07P000
public import Ruler170.FocusRunS07P001
public import Ruler170.FocusRunS07P002
public import Ruler170.FocusRunS07P003
public import Ruler170.FocusRunS07P004
public import Ruler170.FocusRunS07P005
public import Ruler170.FocusRunS07P006
public import Ruler170.FocusRunS07P007
public import Ruler170.FocusRunS07P008

/-! Recubrimiento de la rama 7 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section07

public theorem paidS07 : Closed S07P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans S07P000.run S07P001.run) (Journey.trans S07P002.run S07P003.run)) (Journey.trans (Journey.trans S07P004.run S07P005.run) (Journey.trans S07P006.run (Journey.trans S07P007.run S07P008.run))))
  S07P008.paid

end Ruler170.Focus.Lite.Path.Section07
#print axioms Ruler170.Focus.Lite.Path.Section07.paidS07
