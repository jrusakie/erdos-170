module

public import Ruler170.FocusRunS06P000
public import Ruler170.FocusRunS06P001
public import Ruler170.FocusRunS06P002
public import Ruler170.FocusRunS06P003
public import Ruler170.FocusRunS06P004
public import Ruler170.FocusRunS06P005
public import Ruler170.FocusRunS06P006
public import Ruler170.FocusRunS06P007
public import Ruler170.FocusRunS06P008
public import Ruler170.FocusRunS06P009

/-! Recubrimiento de la rama 6 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section06

public theorem paidS06 : Closed S06P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans S06P000.run S06P001.run) (Journey.trans S06P002.run (Journey.trans S06P003.run S06P004.run))) (Journey.trans (Journey.trans S06P005.run S06P006.run) (Journey.trans S06P007.run (Journey.trans S06P008.run S06P009.run))))
  S06P009.paid

end Ruler170.Focus.Lite.Path.Section06
#print axioms Ruler170.Focus.Lite.Path.Section06.paidS06
