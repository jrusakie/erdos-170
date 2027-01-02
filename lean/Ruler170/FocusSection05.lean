module

public import Ruler170.FocusRunS05P000
public import Ruler170.FocusRunS05P001
public import Ruler170.FocusRunS05P002
public import Ruler170.FocusRunS05P003
public import Ruler170.FocusRunS05P004
public import Ruler170.FocusRunS05P005
public import Ruler170.FocusRunS05P006
public import Ruler170.FocusRunS05P007
public import Ruler170.FocusRunS05P008
public import Ruler170.FocusRunS05P009
public import Ruler170.FocusRunS05P010
public import Ruler170.FocusRunS05P011
public import Ruler170.FocusRunS05P012
public import Ruler170.FocusRunS05P013
public import Ruler170.FocusRunS05P014
public import Ruler170.FocusRunS05P015
public import Ruler170.FocusRunS05P016
public import Ruler170.FocusRunS05P017
public import Ruler170.FocusRunH50P000
public import Ruler170.FocusRunH50P001
public import Ruler170.FocusRunH51P000

/-! Recubrimiento de la rama 5 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section05

public theorem paidH51 : Closed H51P000.start :=
  Closed.back H51P000.run
  H51P000.paid

public theorem paidH50 : Closed H50P000.start :=
  Closed.back (Journey.trans H50P000.run H50P001.run)
  H50P001.paid

public theorem paidS05 : Closed S05P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans S05P000.run S05P001.run) (Journey.trans S05P002.run S05P003.run)) (Journey.trans (Journey.trans S05P004.run S05P005.run) (Journey.trans S05P006.run (Journey.trans S05P007.run S05P008.run)))) (Journey.trans (Journey.trans (Journey.trans S05P009.run S05P010.run) (Journey.trans S05P011.run S05P012.run)) (Journey.trans (Journey.trans S05P013.run S05P014.run) (Journey.trans S05P015.run (Journey.trans S05P016.run S05P017.run)))))
  (Closed.fork (s := S05P017.stop) (a := H50P000.start) (b := H51P000.start)
    (i := 15) (p := ⟨86281134219655,50552605054240⟩) (by decide +kernel) paidH50 paidH51)

end Ruler170.Focus.Lite.Path.Section05
#print axioms Ruler170.Focus.Lite.Path.Section05.paidS05
