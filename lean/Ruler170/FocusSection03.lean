module

public import Ruler170.FocusRunS03P000
public import Ruler170.FocusRunS03P001
public import Ruler170.FocusRunS03P002
public import Ruler170.FocusRunS03P003
public import Ruler170.FocusRunS03P004
public import Ruler170.FocusRunS03P005
public import Ruler170.FocusRunS03P006
public import Ruler170.FocusRunS03P007
public import Ruler170.FocusRunS03P008
public import Ruler170.FocusRunS03P009
public import Ruler170.FocusRunS03P010
public import Ruler170.FocusRunS03P011
public import Ruler170.FocusRunS03P012
public import Ruler170.FocusRunS03P013
public import Ruler170.FocusRunS03P014
public import Ruler170.FocusRunS03P015
public import Ruler170.FocusRunS03P016
public import Ruler170.FocusRunS03P017
public import Ruler170.FocusRunS03P018
public import Ruler170.FocusRunS03P019
public import Ruler170.FocusRunS03P020
public import Ruler170.FocusRunS03P021
public import Ruler170.FocusRunS03P022
public import Ruler170.FocusRunS03P023
public import Ruler170.FocusRunH30P000
public import Ruler170.FocusRunH30P001
public import Ruler170.FocusRunH30P002
public import Ruler170.FocusRunH30P003
public import Ruler170.FocusRunH30P004
public import Ruler170.FocusRunH30P005
public import Ruler170.FocusRunH30P006
public import Ruler170.FocusRunH30P007
public import Ruler170.FocusRunH30P008
public import Ruler170.FocusRunH30P009
public import Ruler170.FocusRunH30P010
public import Ruler170.FocusRunH30P011
public import Ruler170.FocusRunH30P012
public import Ruler170.FocusRunH30P013
public import Ruler170.FocusRunH30P014
public import Ruler170.FocusRunH30P015
public import Ruler170.FocusRunH30P016
public import Ruler170.FocusRunH30P017
public import Ruler170.FocusRunH30P018
public import Ruler170.FocusRunH30P019
public import Ruler170.FocusRunQ300P000
public import Ruler170.FocusRunQ300P001
public import Ruler170.FocusRunQ300P002
public import Ruler170.FocusRunQ300P003
public import Ruler170.FocusRunQ300P004
public import Ruler170.FocusRunQ300P005
public import Ruler170.FocusRunQ300P006
public import Ruler170.FocusRunQ300P007
public import Ruler170.FocusRunQ300P008
public import Ruler170.FocusRunQ300P009
public import Ruler170.FocusRunQ300P010
public import Ruler170.FocusRunQ300P011
public import Ruler170.FocusRunQ301P000
public import Ruler170.FocusRunQ301P001
public import Ruler170.FocusRunQ301P002
public import Ruler170.FocusRunQ301P003
public import Ruler170.FocusRunQ301P004
public import Ruler170.FocusRunQ301P005
public import Ruler170.FocusRunQ301P006
public import Ruler170.FocusRunQ301P007
public import Ruler170.FocusRunQ301P008
public import Ruler170.FocusRunH31P000
public import Ruler170.FocusRunH31P001
public import Ruler170.FocusRunH31P002
public import Ruler170.FocusRunH31P003
public import Ruler170.FocusRunH31P004
public import Ruler170.FocusRunH31P005
public import Ruler170.FocusRunH31P006
public import Ruler170.FocusRunH31P007
public import Ruler170.FocusRunH31P008
public import Ruler170.FocusRunH31P009
public import Ruler170.FocusRunH31P010
public import Ruler170.FocusRunH31P011
public import Ruler170.FocusRunH31P012
public import Ruler170.FocusRunH31P013
public import Ruler170.FocusRunH31P014
public import Ruler170.FocusRunH31P015
public import Ruler170.FocusRunH31P016
public import Ruler170.FocusRunH31P017
public import Ruler170.FocusRunH31P018
public import Ruler170.FocusRunH31P019
public import Ruler170.FocusRunH31P020
public import Ruler170.FocusRunQ310P000
public import Ruler170.FocusRunQ311P000

/-! Recubrimiento de la rama 3 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section03

public theorem paidQ311 : Closed Q311P000.start :=
  Closed.back Q311P000.run
  Q311P000.paid

public theorem paidQ310 : Closed Q310P000.start :=
  Closed.back Q310P000.run
  Q310P000.paid

public theorem paidH31 : Closed H31P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H31P000.run H31P001.run) (Journey.trans H31P002.run (Journey.trans H31P003.run H31P004.run))) (Journey.trans (Journey.trans H31P005.run H31P006.run) (Journey.trans H31P007.run (Journey.trans H31P008.run H31P009.run)))) (Journey.trans (Journey.trans (Journey.trans H31P010.run H31P011.run) (Journey.trans H31P012.run (Journey.trans H31P013.run H31P014.run))) (Journey.trans (Journey.trans H31P015.run (Journey.trans H31P016.run H31P017.run)) (Journey.trans H31P018.run (Journey.trans H31P019.run H31P020.run)))))
  (Closed.fork (s := H31P020.stop) (a := Q310P000.start) (b := Q311P000.start)
    (i := 15) (p := ⟨93402214835935,35721509818901⟩) (by decide +kernel) paidQ310 paidQ311)

public theorem paidQ301 : Closed Q301P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q301P000.run Q301P001.run) (Journey.trans Q301P002.run Q301P003.run)) (Journey.trans (Journey.trans Q301P004.run Q301P005.run) (Journey.trans Q301P006.run (Journey.trans Q301P007.run Q301P008.run))))
  Q301P008.paid

public theorem paidQ300 : Closed Q300P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q300P000.run (Journey.trans Q300P001.run Q300P002.run)) (Journey.trans Q300P003.run (Journey.trans Q300P004.run Q300P005.run))) (Journey.trans (Journey.trans Q300P006.run (Journey.trans Q300P007.run Q300P008.run)) (Journey.trans Q300P009.run (Journey.trans Q300P010.run Q300P011.run))))
  Q300P011.paid

public theorem paidH30 : Closed H30P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H30P000.run H30P001.run) (Journey.trans H30P002.run (Journey.trans H30P003.run H30P004.run))) (Journey.trans (Journey.trans H30P005.run H30P006.run) (Journey.trans H30P007.run (Journey.trans H30P008.run H30P009.run)))) (Journey.trans (Journey.trans (Journey.trans H30P010.run H30P011.run) (Journey.trans H30P012.run (Journey.trans H30P013.run H30P014.run))) (Journey.trans (Journey.trans H30P015.run H30P016.run) (Journey.trans H30P017.run (Journey.trans H30P018.run H30P019.run)))))
  (Closed.fork (s := H30P019.stop) (a := Q300P000.start) (b := Q301P000.start)
    (i := 15) (p := ⟨94663364867485,32231154989628⟩) (by decide +kernel) paidQ300 paidQ301)

public theorem paidS03 : Closed S03P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans S03P000.run (Journey.trans S03P001.run S03P002.run)) (Journey.trans S03P003.run (Journey.trans S03P004.run S03P005.run))) (Journey.trans (Journey.trans S03P006.run (Journey.trans S03P007.run S03P008.run)) (Journey.trans S03P009.run (Journey.trans S03P010.run S03P011.run)))) (Journey.trans (Journey.trans (Journey.trans S03P012.run (Journey.trans S03P013.run S03P014.run)) (Journey.trans S03P015.run (Journey.trans S03P016.run S03P017.run))) (Journey.trans (Journey.trans S03P018.run (Journey.trans S03P019.run S03P020.run)) (Journey.trans S03P021.run (Journey.trans S03P022.run S03P023.run)))))
  (Closed.fork (s := S03P023.stop) (a := H30P000.start) (b := H31P000.start)
    (i := 15) (p := ⟨93881951583135,34440951887860⟩) (by decide +kernel) paidH30 paidH31)

end Ruler170.Focus.Lite.Path.Section03
#print axioms Ruler170.Focus.Lite.Path.Section03.paidS03
