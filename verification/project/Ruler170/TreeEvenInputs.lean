module

public import Ruler170.TreeEvenMesh

/-!
# Grouped integer inputs for the two root rows

The proposed weights come from the direct and tilted examples
of report 2-1. The proof checks the combined disks and equal
end coefficients directly, including the prices of both rows.
-/

@[expose] public section

namespace Ruler170.Branches.Trees.Even

def direct : Book :=
  ⟨22224344000000,
  [⟨3, 89809712900000, 49386361123710, -15086372752909⟩,
   ⟨11, 67400223000000, 42803039789300, -24913721355839⟩,
   ⟨16, 16755873700000, -9931206341990, -4454048789323⟩,
   ⟨22, 6118204800000, 3888119150400, -2269464184777⟩,
   ⟨28, 3873000800000, -2566637630160, -1710251747772⟩,
   ⟨33, 2536947200000, 1614513198080, -947007135767⟩,
   ⟨39, 778342598000, -509814401690, -327862592291⟩],
  [⟨8, 4682055300000, 2093878785042⟩,
   ⟨9, 3621368200000, 1717765763715⟩,
   ⟨10, 1240744633300, 620372316650⟩,
   ⟨11, 28167114000, 14770959195⟩,
   ⟨13, 835178430000, 476124960729⟩,
   ⟨14, 828082670000, 489900314272⟩,
   ⟨15, 204282110000, 125096733269⟩]⟩

def directL : ℤ := -18300000000

theorem direct_paid : direct.paid false directL = true := by decide +kernel

def turned : Book :=
  ⟨10619151000000,
  [⟨3, 66900316400000, 36788483988360, -11238017335850⟩,
   ⟨8, 75146355700000, -54766664034160, -47006325347952⟩,
   ⟨22, 3010502100000, 1913174084550, -1116704477455⟩,
   ⟨39, 212432537000, -139143311735, -89483323214⟩],
  [⟨3, 7514979100000, 2058061786124⟩,
   ⟨4, 7089096800000, 2241769244141⟩,
   ⟨5, 5668857500000, 2004243789915⟩,
   ⟨6, 3897706870000, 1509575379590⟩,
   ⟨7, 2102408400000, 879500533864⟩,
   ⟨8, 657779350000, 294167868159⟩,
   ⟨9, 22275443500, 10566170602⟩,
   ⟨25, 7721420400000, 6104318808922⟩,
   ⟨26, 3923697600000, 3163386137758⟩,
   ⟨27, 1124724105000, 924055144917⟩,
   ⟨28, 47032264000, 39350015246⟩]⟩

def turnedL : ℤ := -5500000000

theorem turned_paid : turned.paid true turnedL = true := by decide +kernel

theorem origin : direct.pass false directL 0 1024 = true := by decide +kernel

end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check direct_paid
#check turned_paid
#check origin
#print axioms direct_paid
#print axioms turned_paid
#print axioms origin
