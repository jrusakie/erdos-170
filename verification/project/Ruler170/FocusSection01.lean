module

public import Ruler170.FocusRunS01P000
public import Ruler170.FocusRunS01P001
public import Ruler170.FocusRunS01P002
public import Ruler170.FocusRunS01P003
public import Ruler170.FocusRunS01P004
public import Ruler170.FocusRunS01P005
public import Ruler170.FocusRunS01P006
public import Ruler170.FocusRunS01P007
public import Ruler170.FocusRunS01P008
public import Ruler170.FocusRunS01P009
public import Ruler170.FocusRunS01P010
public import Ruler170.FocusRunS01P011
public import Ruler170.FocusRunS01P012
public import Ruler170.FocusRunS01P013
public import Ruler170.FocusRunS01P014
public import Ruler170.FocusRunS01P015
public import Ruler170.FocusRunS01P016
public import Ruler170.FocusRunS01P017
public import Ruler170.FocusRunS01P018
public import Ruler170.FocusRunS01P019
public import Ruler170.FocusRunS01P020
public import Ruler170.FocusRunS01P021
public import Ruler170.FocusRunS01P022
public import Ruler170.FocusRunS01P023
public import Ruler170.FocusRunH10P000
public import Ruler170.FocusRunH10P001
public import Ruler170.FocusRunH10P002
public import Ruler170.FocusRunH10P003
public import Ruler170.FocusRunH10P004
public import Ruler170.FocusRunH10P005
public import Ruler170.FocusRunH10P006
public import Ruler170.FocusRunH10P007
public import Ruler170.FocusRunH10P008
public import Ruler170.FocusRunH10P009
public import Ruler170.FocusRunH10P010
public import Ruler170.FocusRunH10P011
public import Ruler170.FocusRunH10P012
public import Ruler170.FocusRunH10P013
public import Ruler170.FocusRunH10P014
public import Ruler170.FocusRunH10P015
public import Ruler170.FocusRunQ100P000
public import Ruler170.FocusRunQ100P001
public import Ruler170.FocusRunQ100P002
public import Ruler170.FocusRunQ100P003
public import Ruler170.FocusRunQ100P004
public import Ruler170.FocusRunQ100P005
public import Ruler170.FocusRunQ100P006
public import Ruler170.FocusRunQ100P007
public import Ruler170.FocusRunQ100P008
public import Ruler170.FocusRunQ100P009
public import Ruler170.FocusRunQ100P010
public import Ruler170.FocusRunQ100P011
public import Ruler170.FocusRunQ100P012
public import Ruler170.FocusRunQ100P013
public import Ruler170.FocusRunQ100P014
public import Ruler170.FocusRunQ100P015
public import Ruler170.FocusRunQ100P016
public import Ruler170.FocusRunQ101P000
public import Ruler170.FocusRunQ101P001
public import Ruler170.FocusRunQ101P002
public import Ruler170.FocusRunQ101P003
public import Ruler170.FocusRunQ101P004
public import Ruler170.FocusRunQ101P005
public import Ruler170.FocusRunQ101P006
public import Ruler170.FocusRunQ101P007
public import Ruler170.FocusRunQ101P008
public import Ruler170.FocusRunQ101P009
public import Ruler170.FocusRunQ101P010
public import Ruler170.FocusRunQ101P011
public import Ruler170.FocusRunQ101P012
public import Ruler170.FocusRunQ101P013
public import Ruler170.FocusRunQ101P014
public import Ruler170.FocusRunQ101P015
public import Ruler170.FocusRunH11P000
public import Ruler170.FocusRunH11P001
public import Ruler170.FocusRunH11P002
public import Ruler170.FocusRunH11P003
public import Ruler170.FocusRunH11P004
public import Ruler170.FocusRunH11P005
public import Ruler170.FocusRunH11P006
public import Ruler170.FocusRunH11P007
public import Ruler170.FocusRunH11P008
public import Ruler170.FocusRunH11P009
public import Ruler170.FocusRunH11P010
public import Ruler170.FocusRunH11P011
public import Ruler170.FocusRunH11P012
public import Ruler170.FocusRunH11P013
public import Ruler170.FocusRunH11P014
public import Ruler170.FocusRunH11P015
public import Ruler170.FocusRunQ110P000
public import Ruler170.FocusRunQ110P001
public import Ruler170.FocusRunQ110P002
public import Ruler170.FocusRunQ110P003
public import Ruler170.FocusRunQ110P004
public import Ruler170.FocusRunQ110P005
public import Ruler170.FocusRunQ110P006
public import Ruler170.FocusRunQ110P007
public import Ruler170.FocusRunQ110P008
public import Ruler170.FocusRunQ110P009
public import Ruler170.FocusRunQ110P010
public import Ruler170.FocusRunQ110P011
public import Ruler170.FocusRunQ110P012
public import Ruler170.FocusRunQ110P013
public import Ruler170.FocusRunQ110P014
public import Ruler170.FocusRunQ110P015
public import Ruler170.FocusRunQ111P000
public import Ruler170.FocusRunQ111P001
public import Ruler170.FocusRunQ111P002
public import Ruler170.FocusRunQ111P003
public import Ruler170.FocusRunQ111P004
public import Ruler170.FocusRunQ111P005
public import Ruler170.FocusRunQ111P006
public import Ruler170.FocusRunQ111P007
public import Ruler170.FocusRunQ111P008
public import Ruler170.FocusRunQ111P009
public import Ruler170.FocusRunQ111P010
public import Ruler170.FocusRunQ111P011
public import Ruler170.FocusRunQ111P012
public import Ruler170.FocusRunQ111P013
public import Ruler170.FocusRunQ111P014
public import Ruler170.FocusRunQ111P015

/-! Recubrimiento de la rama 1 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section01

public theorem paidQ111 : Closed Q111P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans Q111P000.run Q111P001.run) (Journey.trans Q111P002.run Q111P003.run)) (Journey.trans (Journey.trans Q111P004.run Q111P005.run) (Journey.trans Q111P006.run Q111P007.run))) (Journey.trans (Journey.trans (Journey.trans Q111P008.run Q111P009.run) (Journey.trans Q111P010.run Q111P011.run)) (Journey.trans (Journey.trans Q111P012.run Q111P013.run) (Journey.trans Q111P014.run Q111P015.run))))
  Q111P015.paid

public theorem paidQ110 : Closed Q110P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans Q110P000.run Q110P001.run) (Journey.trans Q110P002.run Q110P003.run)) (Journey.trans (Journey.trans Q110P004.run Q110P005.run) (Journey.trans Q110P006.run Q110P007.run))) (Journey.trans (Journey.trans (Journey.trans Q110P008.run Q110P009.run) (Journey.trans Q110P010.run Q110P011.run)) (Journey.trans (Journey.trans Q110P012.run Q110P013.run) (Journey.trans Q110P014.run Q110P015.run))))
  Q110P015.paid

public theorem paidH11 : Closed H11P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H11P000.run H11P001.run) (Journey.trans H11P002.run H11P003.run)) (Journey.trans (Journey.trans H11P004.run H11P005.run) (Journey.trans H11P006.run H11P007.run))) (Journey.trans (Journey.trans (Journey.trans H11P008.run H11P009.run) (Journey.trans H11P010.run H11P011.run)) (Journey.trans (Journey.trans H11P012.run H11P013.run) (Journey.trans H11P014.run H11P015.run))))
  (Closed.fork (s := H11P015.stop) (a := Q110P000.start) (b := Q111P000.start)
    (i := 15) (p := ⟨98246700024245,18643656678505⟩) (by decide +kernel) paidQ110 paidQ111)

public theorem paidQ101 : Closed Q101P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans Q101P000.run Q101P001.run) (Journey.trans Q101P002.run Q101P003.run)) (Journey.trans (Journey.trans Q101P004.run Q101P005.run) (Journey.trans Q101P006.run Q101P007.run))) (Journey.trans (Journey.trans (Journey.trans Q101P008.run Q101P009.run) (Journey.trans Q101P010.run Q101P011.run)) (Journey.trans (Journey.trans Q101P012.run Q101P013.run) (Journey.trans Q101P014.run Q101P015.run))))
  Q101P015.paid

public theorem paidQ100 : Closed Q100P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans Q100P000.run Q100P001.run) (Journey.trans Q100P002.run Q100P003.run)) (Journey.trans (Journey.trans Q100P004.run Q100P005.run) (Journey.trans Q100P006.run Q100P007.run))) (Journey.trans (Journey.trans (Journey.trans Q100P008.run Q100P009.run) (Journey.trans Q100P010.run Q100P011.run)) (Journey.trans (Journey.trans Q100P012.run Q100P013.run) (Journey.trans Q100P014.run (Journey.trans Q100P015.run Q100P016.run)))))
  Q100P016.paid

public theorem paidH10 : Closed H10P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H10P000.run H10P001.run) (Journey.trans H10P002.run H10P003.run)) (Journey.trans (Journey.trans H10P004.run H10P005.run) (Journey.trans H10P006.run H10P007.run))) (Journey.trans (Journey.trans (Journey.trans H10P008.run H10P009.run) (Journey.trans H10P010.run H10P011.run)) (Journey.trans (Journey.trans H10P012.run H10P013.run) (Journey.trans H10P014.run H10P015.run))))
  (Closed.fork (s := H10P015.stop) (a := Q100P000.start) (b := Q101P000.start)
    (i := 15) (p := ⟨99012437764947,14019171439232⟩) (by decide +kernel) paidQ100 paidQ101)

public theorem paidS01 : Closed S01P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans S01P000.run (Journey.trans S01P001.run S01P002.run)) (Journey.trans S01P003.run (Journey.trans S01P004.run S01P005.run))) (Journey.trans (Journey.trans S01P006.run (Journey.trans S01P007.run S01P008.run)) (Journey.trans S01P009.run (Journey.trans S01P010.run S01P011.run)))) (Journey.trans (Journey.trans (Journey.trans S01P012.run (Journey.trans S01P013.run S01P014.run)) (Journey.trans S01P015.run (Journey.trans S01P016.run S01P017.run))) (Journey.trans (Journey.trans S01P018.run (Journey.trans S01P019.run S01P020.run)) (Journey.trans S01P021.run (Journey.trans S01P022.run S01P023.run)))))
  (Closed.fork (s := S01P023.stop) (a := H10P000.start) (b := H11P000.start)
    (i := 15) (p := ⟨98656668939641,16335901375011⟩) (by decide +kernel) paidH10 paidH11)

end Ruler170.Focus.Lite.Path.Section01
#print axioms Ruler170.Focus.Lite.Path.Section01.paidS01
