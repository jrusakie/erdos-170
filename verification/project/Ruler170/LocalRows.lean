module

public import Ruler170.Intervals

/-!
# Scalar checks on the twelve boxes of Appendix C

The entries are rounded outwards. In particular these are *weaker* bounds
than the ones recovered from the multiplier files. Both external arithmetic
paths independently compare their conclusions to these entries.
-/

@[expose] public section
open MeasureTheory
noncomputable section

namespace Ruler170.Localization
open Windows

def leaf1 : Leaf :=
  ⟨0.6232490321, 0.0002300000, 0.0000064403, 0.0003406770,
   0.0069950260, 0.0025491429, 0.0030389872, 0.6296467063,
   -0.0634397563, -0.1212955860, -0.0613841455, -0.1173860069, -0.1666596924⟩

theorem valid1 : leaf1.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf1]

def leaf2 : Leaf :=
  ⟨0.6226023952, 0.0005800000, 0.0000082556, 0.0006568691,
   0.0092583954, 0.0032284347, 0.0035225113, 0.6299909372,
   -0.0634744140, -0.1216193016, -0.0612948115, -0.1172245383, -0.1665153361⟩

theorem valid2 : leaf2.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf2]

def leaf3 : Leaf :=
  ⟨0.6224619131, 0.0010700000, 0.0000087187, 0.0009735987,
   0.0100383527, 0.0034046211, 0.0036011136, 0.6300498113,
   -0.0634803153, -0.1218247420, -0.0613317917, -0.1172350683, -0.1665469888⟩

theorem valid3 : leaf3.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf3]

def leaf4 : Leaf :=
  ⟨0.6224343542, 0.0015700000, 0.0000088208, 0.0012876163,
   0.0103554426, 0.0034231188, 0.0035785827, 0.6300281778,
   -0.0634780305, -0.1218564329, -0.0614015248, -0.1173136742, -0.1666494060⟩

theorem valid4 : leaf4.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf4]

def leaf5 : Leaf :=
  ⟨0.6219226811, 0.0021700000, 0.0000100825, 0.0017261515,
   0.0122153656, 0.0040076942, 0.0040305073, 0.6302871140,
   -0.0635039679, -0.1222136299, -0.0613643437, -0.1172323361, -0.1665740287⟩

theorem valid5 : leaf5.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf5]

def leaf6 : Leaf :=
  ⟨0.6219849862, 0.0028600000, 0.0000100314, 0.0021577663,
   0.0123975835, 0.0039690668, 0.0039690668, 0.6302142725,
   -0.0634970115, -0.1222425376, -0.0614742612, -0.1173577664, -0.1667466614⟩

theorem valid6 : leaf6.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf6]

def leaf7 : Leaf :=
  ⟨0.6221843762, 0.0035700000, 0.0000098604, 0.0025883909,
   0.0121072706, 0.0038045609, 0.0038045609, 0.6301032263,
   -0.0634848917, -0.1222403644, -0.0616064180, -0.1175106249, -0.1669468631⟩

theorem valid7 : leaf7.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf7]

def leaf8 : Leaf :=
  ⟨0.6225071844, 0.0042600000, 0.0000095853, 0.0030162967,
   0.0114846901, 0.0034862241, 0.0034862241, 0.6299195897,
   -0.0634664808, -0.1222162636, -0.0617642726, -0.1176975114, -0.1671803286⟩

theorem valid8 : leaf8.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf8]

def leaf9 : Leaf :=
  ⟨0.6229246792, 0.0049900000, 0.0000091332, 0.0034442399,
   0.0103629525, 0.0030872382, 0.0030872382, 0.6296850593,
   -0.0634435409, -0.1221629971, -0.0619329171, -0.1179049659, -0.1674419633⟩

theorem valid9 : leaf9.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf9]

def leaf10 : Leaf :=
  ⟨0.6234995835, 0.0056500000, 0.0000087248, 0.0038719886,
   0.0089483208, 0.0025153141, 0.0025370947, 0.6293591050,
   -0.0634109786, -0.1221038120, -0.0621336347, -0.1181069542, -0.1677118756⟩

theorem valid10 : leaf10.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf10]

def leaf11 : Leaf :=
  ⟨0.6243905517, 0.0063900000, 0.0000079505, 0.0042897093,
   0.0059484779, 0.0016555903, 0.0016559145, 0.6288425420,
   -0.0633568347, -0.1219207480, -0.0624271528, -0.1184059022, -0.1680609322⟩

theorem valid11 : leaf11.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf11]

def leaf12 : Leaf :=
  ⟨0.6253354027, 0.0070400000, 0.0000071566, 0.0046158907,
   0.0027973299, 0.0007255256, 0.0007255256, 0.6281705828,
   -0.0632874041, -0.1219085749, -0.0627772209, -0.1187774767, -0.1684006786⟩

theorem valid12 : leaf12.Valid := by
  norm_num [Leaf.Valid, Leaf.cost, Leaf.price, Leaf.delta, Leaf.eps, edge, c₁, c₂, c₃, leaf12]

/-- The non-formal localization premise only asks for linear inequalities. -/
def boxes := [leaf1,leaf2,leaf3,leaf4,leaf5,leaf6,leaf7,leaf8,leaf9,leaf10,leaf11,leaf12]

def Rows (μ : Measure ℝ) (s₁₆ s₂₀ s₄₀ : ℝ) : Prop :=
  Uniform μ s₁₆ s₂₀ s₄₀ ∧ ∃ L ∈ boxes, L.Tests μ s₁₆ s₂₀

def Located (μ : Measure ℝ) : Prop := Rows μ (waste μ 0.16) (waste μ 0.20) (waste μ 0.40)

theorem Located.bounds {μ : Measure ℝ} (H : Located μ) :
    Common μ ∧ ∃ L : Leaf, L.Valid ∧ L.Holds μ := by
  obtain ⟨h,L,mem,t⟩ := H
  unfold boxes at mem
  refine ⟨h,L,?_,t⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12

end Ruler170.Localization
#print axioms Ruler170.Localization.Located.bounds
