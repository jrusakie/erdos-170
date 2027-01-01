module

public import Ruler170.FocusRunS08P000
public import Ruler170.FocusRunS08P001
public import Ruler170.FocusRunS08P002
public import Ruler170.FocusRunS08P003
public import Ruler170.FocusRunS08P004
public import Ruler170.FocusRunS08P005
public import Ruler170.FocusRunS08P006
public import Ruler170.FocusRunS08P007
public import Ruler170.FocusRunS08P008

/-! Recubrimiento de la rama 8 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section08

public theorem paidS08 : Closed S08P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans S08P000.run S08P001.run) (Journey.trans S08P002.run S08P003.run)) (Journey.trans (Journey.trans S08P004.run S08P005.run) (Journey.trans S08P006.run (Journey.trans S08P007.run S08P008.run))))
  S08P008.paid

end Ruler170.Focus.Lite.Path.Section08
#print axioms Ruler170.Focus.Lite.Path.Section08.paidS08
