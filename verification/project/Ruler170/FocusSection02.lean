module

public import Ruler170.FocusRunS02P000
public import Ruler170.FocusRunS02P001
public import Ruler170.FocusRunS02P002
public import Ruler170.FocusRunS02P003
public import Ruler170.FocusRunS02P004
public import Ruler170.FocusRunS02P005
public import Ruler170.FocusRunS02P006
public import Ruler170.FocusRunS02P007
public import Ruler170.FocusRunS02P008
public import Ruler170.FocusRunS02P009
public import Ruler170.FocusRunS02P010
public import Ruler170.FocusRunS02P011
public import Ruler170.FocusRunS02P012
public import Ruler170.FocusRunS02P013
public import Ruler170.FocusRunS02P014
public import Ruler170.FocusRunS02P015
public import Ruler170.FocusRunS02P016
public import Ruler170.FocusRunS02P017
public import Ruler170.FocusRunS02P018
public import Ruler170.FocusRunS02P019
public import Ruler170.FocusRunS02P020
public import Ruler170.FocusRunS02P021
public import Ruler170.FocusRunS02P022
public import Ruler170.FocusRunS02P023
public import Ruler170.FocusRunS02P024
public import Ruler170.FocusRunH20P000
public import Ruler170.FocusRunH20P001
public import Ruler170.FocusRunH20P002
public import Ruler170.FocusRunH20P003
public import Ruler170.FocusRunH20P004
public import Ruler170.FocusRunH20P005
public import Ruler170.FocusRunH20P006
public import Ruler170.FocusRunH20P007
public import Ruler170.FocusRunH20P008
public import Ruler170.FocusRunH20P009
public import Ruler170.FocusRunH20P010
public import Ruler170.FocusRunH20P011
public import Ruler170.FocusRunH20P012
public import Ruler170.FocusRunH20P013
public import Ruler170.FocusRunH20P014
public import Ruler170.FocusRunH20P015
public import Ruler170.FocusRunH20P016
public import Ruler170.FocusRunH20P017
public import Ruler170.FocusRunH20P018
public import Ruler170.FocusRunH20P019
public import Ruler170.FocusRunH20P020
public import Ruler170.FocusRunH20P021
public import Ruler170.FocusRunH20P022
public import Ruler170.FocusRunH20P023
public import Ruler170.FocusRunQ200P000
public import Ruler170.FocusRunQ200P001
public import Ruler170.FocusRunQ200P002
public import Ruler170.FocusRunQ200P003
public import Ruler170.FocusRunQ200P004
public import Ruler170.FocusRunQ200P005
public import Ruler170.FocusRunQ200P006
public import Ruler170.FocusRunQ200P007
public import Ruler170.FocusRunQ200P008
public import Ruler170.FocusRunQ200P009
public import Ruler170.FocusRunQ200P010
public import Ruler170.FocusRunQ200P011
public import Ruler170.FocusRunQ200P012
public import Ruler170.FocusRunQ201P000
public import Ruler170.FocusRunQ201P001
public import Ruler170.FocusRunQ201P002
public import Ruler170.FocusRunQ201P003
public import Ruler170.FocusRunQ201P004
public import Ruler170.FocusRunQ201P005
public import Ruler170.FocusRunQ201P006
public import Ruler170.FocusRunQ201P007
public import Ruler170.FocusRunQ201P008
public import Ruler170.FocusRunQ201P009
public import Ruler170.FocusRunQ201P010
public import Ruler170.FocusRunQ201P011
public import Ruler170.FocusRunQ201P012
public import Ruler170.FocusRunH21P000
public import Ruler170.FocusRunH21P001
public import Ruler170.FocusRunH21P002
public import Ruler170.FocusRunH21P003
public import Ruler170.FocusRunH21P004
public import Ruler170.FocusRunH21P005
public import Ruler170.FocusRunH21P006
public import Ruler170.FocusRunH21P007
public import Ruler170.FocusRunH21P008
public import Ruler170.FocusRunH21P009
public import Ruler170.FocusRunH21P010
public import Ruler170.FocusRunH21P011
public import Ruler170.FocusRunH21P012
public import Ruler170.FocusRunH21P013
public import Ruler170.FocusRunH21P014
public import Ruler170.FocusRunH21P015
public import Ruler170.FocusRunH21P016
public import Ruler170.FocusRunH21P017
public import Ruler170.FocusRunH21P018
public import Ruler170.FocusRunH21P019
public import Ruler170.FocusRunH21P020
public import Ruler170.FocusRunH21P021
public import Ruler170.FocusRunH21P022
public import Ruler170.FocusRunH21P023
public import Ruler170.FocusRunH21P024
public import Ruler170.FocusRunQ210P000
public import Ruler170.FocusRunQ210P001
public import Ruler170.FocusRunQ210P002
public import Ruler170.FocusRunQ210P003
public import Ruler170.FocusRunQ210P004
public import Ruler170.FocusRunQ210P005
public import Ruler170.FocusRunQ210P006
public import Ruler170.FocusRunQ210P007
public import Ruler170.FocusRunQ210P008
public import Ruler170.FocusRunQ210P009
public import Ruler170.FocusRunQ210P010
public import Ruler170.FocusRunQ210P011
public import Ruler170.FocusRunQ210P012
public import Ruler170.FocusRunQ211P000
public import Ruler170.FocusRunQ211P001
public import Ruler170.FocusRunQ211P002
public import Ruler170.FocusRunQ211P003
public import Ruler170.FocusRunQ211P004
public import Ruler170.FocusRunQ211P005
public import Ruler170.FocusRunQ211P006
public import Ruler170.FocusRunQ211P007
public import Ruler170.FocusRunQ211P008
public import Ruler170.FocusRunQ211P009
public import Ruler170.FocusRunQ211P010
public import Ruler170.FocusRunQ211P011
public import Ruler170.FocusRunQ211P012

/-! Recubrimiento de la rama 2 desde el corte del tronco. -/

namespace Ruler170.Focus.Lite.Path.Section02

public theorem paidQ211 : Closed Q211P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q211P000.run (Journey.trans Q211P001.run Q211P002.run)) (Journey.trans Q211P003.run (Journey.trans Q211P004.run Q211P005.run))) (Journey.trans (Journey.trans Q211P006.run (Journey.trans Q211P007.run Q211P008.run)) (Journey.trans (Journey.trans Q211P009.run Q211P010.run) (Journey.trans Q211P011.run Q211P012.run))))
  Q211P012.paid

public theorem paidQ210 : Closed Q210P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q210P000.run (Journey.trans Q210P001.run Q210P002.run)) (Journey.trans Q210P003.run (Journey.trans Q210P004.run Q210P005.run))) (Journey.trans (Journey.trans Q210P006.run (Journey.trans Q210P007.run Q210P008.run)) (Journey.trans (Journey.trans Q210P009.run Q210P010.run) (Journey.trans Q210P011.run Q210P012.run))))
  Q210P012.paid

public theorem paidH21 : Closed H21P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H21P000.run (Journey.trans H21P001.run H21P002.run)) (Journey.trans H21P003.run (Journey.trans H21P004.run H21P005.run))) (Journey.trans (Journey.trans H21P006.run (Journey.trans H21P007.run H21P008.run)) (Journey.trans H21P009.run (Journey.trans H21P010.run H21P011.run)))) (Journey.trans (Journey.trans (Journey.trans H21P012.run (Journey.trans H21P013.run H21P014.run)) (Journey.trans H21P015.run (Journey.trans H21P016.run H21P017.run))) (Journey.trans (Journey.trans H21P018.run (Journey.trans H21P019.run H21P020.run)) (Journey.trans (Journey.trans H21P021.run H21P022.run) (Journey.trans H21P023.run H21P024.run)))))
  (Closed.fork (s := H21P024.stop) (a := Q210P000.start) (b := Q211P000.start)
    (i := 15) (p := ⟨96069771978633,27759663398056⟩) (by decide +kernel) paidQ210 paidQ211)

public theorem paidQ201 : Closed Q201P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q201P000.run (Journey.trans Q201P001.run Q201P002.run)) (Journey.trans Q201P003.run (Journey.trans Q201P004.run Q201P005.run))) (Journey.trans (Journey.trans Q201P006.run (Journey.trans Q201P007.run Q201P008.run)) (Journey.trans (Journey.trans Q201P009.run Q201P010.run) (Journey.trans Q201P011.run Q201P012.run))))
  Q201P012.paid

public theorem paidQ200 : Closed Q200P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans Q200P000.run (Journey.trans Q200P001.run Q200P002.run)) (Journey.trans Q200P003.run (Journey.trans Q200P004.run Q200P005.run))) (Journey.trans (Journey.trans Q200P006.run (Journey.trans Q200P007.run Q200P008.run)) (Journey.trans (Journey.trans Q200P009.run Q200P010.run) (Journey.trans Q200P011.run Q200P012.run))))
  Q200P012.paid

public theorem paidH20 : Closed H20P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans H20P000.run (Journey.trans H20P001.run H20P002.run)) (Journey.trans H20P003.run (Journey.trans H20P004.run H20P005.run))) (Journey.trans (Journey.trans H20P006.run (Journey.trans H20P007.run H20P008.run)) (Journey.trans H20P009.run (Journey.trans H20P010.run H20P011.run)))) (Journey.trans (Journey.trans (Journey.trans H20P012.run (Journey.trans H20P013.run H20P014.run)) (Journey.trans H20P015.run (Journey.trans H20P016.run H20P017.run))) (Journey.trans (Journey.trans H20P018.run (Journey.trans H20P019.run H20P020.run)) (Journey.trans H20P021.run (Journey.trans H20P022.run H20P023.run)))))
  (Closed.fork (s := H20P023.stop) (a := Q200P000.start) (b := Q201P000.start)
    (i := 15) (p := ⟨97265092492318,23227177668862⟩) (by decide +kernel) paidQ200 paidQ201)

public theorem paidS02 : Closed S02P000.start :=
  Closed.back (Journey.trans (Journey.trans (Journey.trans (Journey.trans S02P000.run (Journey.trans S02P001.run S02P002.run)) (Journey.trans S02P003.run (Journey.trans S02P004.run S02P005.run))) (Journey.trans (Journey.trans S02P006.run (Journey.trans S02P007.run S02P008.run)) (Journey.trans S02P009.run (Journey.trans S02P010.run S02P011.run)))) (Journey.trans (Journey.trans (Journey.trans S02P012.run (Journey.trans S02P013.run S02P014.run)) (Journey.trans S02P015.run (Journey.trans S02P016.run S02P017.run))) (Journey.trans (Journey.trans S02P018.run (Journey.trans S02P019.run S02P020.run)) (Journey.trans (Journey.trans S02P021.run S02P022.run) (Journey.trans S02P023.run S02P024.run)))))
  (Closed.fork (s := S02P024.stop) (a := H20P000.start) (b := H21P000.start)
    (i := 15) (p := ⟨96693993152220,25500425256815⟩) (by decide +kernel) paidH20 paidH21)

end Ruler170.Focus.Lite.Path.Section02
#print axioms Ruler170.Focus.Lite.Path.Section02.paidS02
