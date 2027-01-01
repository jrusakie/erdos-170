module

public import Ruler170.FocusRunS04P000
public import Ruler170.FocusRunS04P001
public import Ruler170.FocusRunS04P002
public import Ruler170.FocusRunS04P003
public import Ruler170.FocusRunS04P004
public import Ruler170.FocusRunS04P005
public import Ruler170.FocusRunS04P006
public import Ruler170.FocusRunS04P007
public import Ruler170.FocusRunS04P008
public import Ruler170.FocusRunS04P009
public import Ruler170.FocusRunS04P010
public import Ruler170.FocusRunS04P011
public import Ruler170.FocusRunS04P012
public import Ruler170.FocusRunS04P013
public import Ruler170.FocusRunS04P014
public import Ruler170.FocusRunS04P015
public import Ruler170.FocusRunS04P016
public import Ruler170.FocusRunS04P017
public import Ruler170.FocusRunS04P018
public import Ruler170.FocusRunS04P019
public import Ruler170.FocusRunS04P020
public import Ruler170.FocusRunS04P021
public import Ruler170.FocusRunS04P022
public import Ruler170.FocusRunS04P023
public import Ruler170.FocusRunS04P024
public import Ruler170.FocusRunH40P000
public import Ruler170.FocusRunH40P001
public import Ruler170.FocusRunH40P002
public import Ruler170.FocusRunH40P003
public import Ruler170.FocusRunH40P004
public import Ruler170.FocusRunH40P005
public import Ruler170.FocusRunH40P006
public import Ruler170.FocusRunH40P007
public import Ruler170.FocusRunH40P008
public import Ruler170.FocusRunH40P009
public import Ruler170.FocusRunH40P010
public import Ruler170.FocusRunH41P000
public import Ruler170.FocusRunH41P001
public import Ruler170.FocusRunH41P002
public import Ruler170.FocusRunH41P003
public import Ruler170.FocusRunH41P004

/-! Recubrimiento de la rama 4 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section04

public theorem paidH41 : Closed H41P000.start :=
  Closed.back (Journey.trans (Journey.trans H41P000.run H41P001.run) (Journey.trans H41P002.run (Journey.trans H41P003.run H41P004.run)))
  H41P004.paid

public theorem paidH40 : Closed H40P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans H40P000.run H40P001.run) (Journey.trans H40P002.run (Journey.trans H40P003.run H40P004.run))) (Journey.trans (Journey.trans H40P005.run (Journey.trans H40P006.run H40P007.run)) (Journey.trans H40P008.run (Journey.trans H40P009.run H40P010.run))))
  H40P010.paid

public theorem paidS04 : Closed S04P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans S04P000.run (Journey.trans S04P001.run S04P002.run)) (Journey.trans S04P003.run (Journey.trans S04P004.run S04P005.run))) (Journey.trans (Journey.trans S04P006.run (Journey.trans S04P007.run S04P008.run)) (Journey.trans S04P009.run (Journey.trans S04P010.run S04P011.run)))) (Journey.trans (Journey.trans (Journey.trans S04P012.run (Journey.trans S04P013.run S04P014.run)) (Journey.trans S04P015.run (Journey.trans S04P016.run S04P017.run))) (Journey.trans (Journey.trans S04P018.run (Journey.trans S04P019.run S04P020.run)) (Journey.trans (Journey.trans S04P021.run S04P022.run) (Journey.trans S04P023.run S04P024.run)))))
  (Closed.fork (s := S04P024.stop) (a := H40P000.start) (b := H41P000.start)
    (i := 15) (p := ⟨90245245372628,43078947150949⟩) (by decide +kernel) paidH40 paidH41)

end Ruler170.Focus.Lite.Path.Section04
#print axioms Ruler170.Focus.Lite.Path.Section04.paidS04
