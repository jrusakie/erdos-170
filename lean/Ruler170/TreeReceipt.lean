module

public import Ruler170.TreeTicket

/-!
# All 324 goals as rational data

This copy is for exact evaluation, without parsing source text.
Each rational record is identified with the corresponding pair
of real records by a proof. The list order is also checked.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization

def ticket1 : Ticket :=
  ⟨0.6232490321, 0.0002300000, 0.0000064403, 0.0003406770,
   0.0069950260, 0.0025491429, 0.0030389872, 0.6296467063,
   -0.0634397563, -0.1212955860, -0.0613841455, -0.1173860069, -0.1666596924,
   0.17, 0.16, 0.16, 0.05, 0.05,
   -999252747775217/18889465931478580854784, 4242751136953197/9223372036854775808⟩

theorem match1 : (ticket1.leaf,ticket1.pick) = (leaf1,pick1) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket1,leaf1,pick1]

def ticket2 : Ticket :=
  ⟨0.6226023952, 0.0005800000, 0.0000082556, 0.0006568691,
   0.0092583954, 0.0032284347, 0.0035225113, 0.6299909372,
   -0.0634744140, -0.1216193016, -0.0612948115, -0.1172245383, -0.1665153361,
   0.18, 0.16, 0.16, 0.05, 0.05,
   -6354416339349395/18889465931478580854784, 2674777890687885/2305843009213693952⟩

theorem match2 : (ticket2.leaf,ticket2.pick) = (leaf2,pick2) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket2,leaf2,pick2]

def ticket3 : Ticket :=
  ⟨0.6224619131, 0.0010700000, 0.0000087187, 0.0009735987,
   0.0100383527, 0.0034046211, 0.0036011136, 0.6300498113,
   -0.0634803153, -0.1218247420, -0.0613317917, -0.1172350683, -0.1665469888,
   0.16, 0.16, 0.16, 0.05, 0.05,
   -5406637386237457/4722366482869645213696, 4934504039717305/2305843009213693952⟩

theorem match3 : (ticket3.leaf,ticket3.pick) = (leaf3,pick3) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket3,leaf3,pick3]

def ticket4 : Ticket :=
  ⟨0.6224343542, 0.0015700000, 0.0000088208, 0.0012876163,
   0.0103554426, 0.0034231188, 0.0035785827, 0.6300281778,
   -0.0634780305, -0.1218564329, -0.0614015248, -0.1173136742, -0.1666494060,
   0.16, 0.16, 0.16, 0.05, 0.05,
   -2910040285906347/1180591620717411303424, 7240347048930999/2305843009213693952⟩

theorem match4 : (ticket4.leaf,ticket4.pick) = (leaf4,pick4) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket4,leaf4,pick4]

def ticket5 : Ticket :=
  ⟨0.6219226811, 0.0021700000, 0.0000100825, 0.0017261515,
   0.0122153656, 0.0040076942, 0.0040305073, 0.6302871140,
   -0.0635039679, -0.1222136299, -0.0613643437, -0.1172323361, -0.1665740287,
   0.16, 0.18, 0.17, 0.05, 0.05,
   -2779643941398109/590295810358705651712, 1250919832498429/288230376151711744⟩

theorem match5 : (ticket5.leaf,ticket5.pick) = (leaf5,pick5) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket5,leaf5,pick5]

def ticket6 : Ticket :=
  ⟨0.6219849862, 0.0028600000, 0.0000100314, 0.0021577663,
   0.0123975835, 0.0039690668, 0.0039690668, 0.6302142725,
   -0.0634970115, -0.1222425376, -0.0614742612, -0.1173577664, -0.1667466614,
   0.17, 0.16, 0.18, 0.05, 0.05,
   -4828383610410069/590295810358705651712, 6594711006351165/1152921504606846976⟩

theorem match6 : (ticket6.leaf,ticket6.pick) = (leaf6,pick6) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket6,leaf6,pick6]

def ticket7 : Ticket :=
  ⟨0.6221843762, 0.0035700000, 0.0000098604, 0.0025883909,
   0.0121072706, 0.0038045609, 0.0038045609, 0.6301032263,
   -0.0634848917, -0.1222403644, -0.0616064180, -0.1175106249, -0.1669468631,
   0.16, 0.16, 0.18, 0.05, 0.05,
   -7523261073440667/590295810358705651712, 8231859542892887/1152921504606846976⟩

theorem match7 : (ticket7.leaf,ticket7.pick) = (leaf7,pick7) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket7,leaf7,pick7]

def ticket8 : Ticket :=
  ⟨0.6225071844, 0.0042600000, 0.0000095853, 0.0030162967,
   0.0114846901, 0.0034862241, 0.0034862241, 0.6299195897,
   -0.0634664808, -0.1222162636, -0.0617642726, -0.1176975114, -0.1671803286,
   0.17, 0.16, 0.18, 0.05, 0.05,
   -5356226124032823/295147905179352825856, 306965350601573/36028797018963968⟩

theorem match8 : (ticket8.leaf,ticket8.pick) = (leaf8,pick8) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket8,leaf8,pick8]

def ticket9 : Ticket :=
  ⟨0.6229246792, 0.0049900000, 0.0000091332, 0.0034442399,
   0.0103629525, 0.0030872382, 0.0030872382, 0.6296850593,
   -0.0634435409, -0.1221629971, -0.0619329171, -0.1179049659, -0.1674419633,
   0.16, 0.16, 0.18, 0.05, 0.05,
   -3674606176878201/147573952589676412928, 2876539153994083/288230376151711744⟩

theorem match9 : (ticket9.leaf,ticket9.pick) = (leaf9,pick9) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket9,leaf9,pick9]

def ticket10 : Ticket :=
  ⟨0.6234995835, 0.0056500000, 0.0000087248, 0.0038719886,
   0.0089483208, 0.0025153141, 0.0025370947, 0.6293591050,
   -0.0634109786, -0.1221038120, -0.0621336347, -0.1181069542, -0.1677118756,
   0.16, 0.16, 0.16, 0.05, 0.05,
   -4710929501543945/147573952589676412928, 6514006501028685/576460752303423488⟩

theorem match10 : (ticket10.leaf,ticket10.pick) = (leaf10,pick10) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket10,leaf10,pick10]

def ticket11 : Ticket :=
  ⟨0.6243905517, 0.0063900000, 0.0000079505, 0.0042897093,
   0.0059484779, 0.0016555903, 0.0016559145, 0.6288425420,
   -0.0633568347, -0.1219207480, -0.0624271528, -0.1184059022, -0.1680609322,
   0.16, 0.16, 0.16, 0.05, 0.06,
   -3012877194768463/73786976294838206464, 920896051804719/72057594037927936⟩

theorem match11 : (ticket11.leaf,ticket11.pick) = (leaf11,pick11) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket11,leaf11,pick11]

def ticket12 : Ticket :=
  ⟨0.6253354027, 0.0070400000, 0.0000071566, 0.0046158907,
   0.0027973299, 0.0007255256, 0.0007255256, 0.6281705828,
   -0.0632874041, -0.1219085749, -0.0627772209, -0.1187774767, -0.1684006786,
   0.17, 0.16, 0.18, 0.16, 0.05,
   -7314001208668507/147573952589676412928, 8116567392432203/576460752303423488⟩

theorem match12 : (ticket12.leaf,ticket12.pick) = (leaf12,pick12) := by
  norm_num [Ticket.leaf,Ticket.pick,ticket12,leaf12,pick12]

def tickets : List Ticket :=
  [ticket1,ticket2,ticket3,ticket4,ticket5,ticket6,
    ticket7,ticket8,ticket9,ticket10,ticket11,ticket12]

def receipts : List (List Job) := tickets.map Ticket.jobs

def requested : Alternatives := receipts.map (List.map Job.read)

theorem identical : tickets.map (fun t ↦ (t.leaf,t.pick)) = selections := by
  simp only [tickets,selections,List.map_cons,List.map_nil,match1,match2,match3,match4,match5,match6,
    match7,match8,match9,match10,match11,match12]

theorem requested_eq : requested = finalRows := by
  rw [requested,receipts,List.map_map,finalRows,← identical,List.map_map]
  apply List.map_congr_left
  intro t _
  exact t.same

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.requested_eq
