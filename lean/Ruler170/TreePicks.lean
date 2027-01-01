module

public import Ruler170.TreeMoments

/-!
# Exact data selecting 27 inequalities per leaf

The five widths can be larger than the requested widths. The
last two entries of each tuple are the actual dyadic coefficients
in the multiplier archive. No trigonometric calculation occurs here.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization

def pick1 : Pick :=
  ⟨0.17, 0.16, 0.16, 0.05, 0.05,
   -999252747775217/18889465931478580854784, 4242751136953197/9223372036854775808⟩

theorem fit1 : pick1.Fits leaf1 := by
  constructor <;> norm_num [pick1,leaf1,mem_Icc,mem_Ico,abs_le]

def pick2 : Pick :=
  ⟨0.18, 0.16, 0.16, 0.05, 0.05,
   -6354416339349395/18889465931478580854784, 2674777890687885/2305843009213693952⟩

theorem fit2 : pick2.Fits leaf2 := by
  constructor <;> norm_num [pick2,leaf2,mem_Icc,mem_Ico,abs_le]

def pick3 : Pick :=
  ⟨0.16, 0.16, 0.16, 0.05, 0.05,
   -5406637386237457/4722366482869645213696, 4934504039717305/2305843009213693952⟩

theorem fit3 : pick3.Fits leaf3 := by
  constructor <;> norm_num [pick3,leaf3,mem_Icc,mem_Ico,abs_le]

def pick4 : Pick :=
  ⟨0.16, 0.16, 0.16, 0.05, 0.05,
   -2910040285906347/1180591620717411303424, 7240347048930999/2305843009213693952⟩

theorem fit4 : pick4.Fits leaf4 := by
  constructor <;> norm_num [pick4,leaf4,mem_Icc,mem_Ico,abs_le]

def pick5 : Pick :=
  ⟨0.16, 0.18, 0.17, 0.05, 0.05,
   -2779643941398109/590295810358705651712, 1250919832498429/288230376151711744⟩

theorem fit5 : pick5.Fits leaf5 := by
  constructor <;> norm_num [pick5,leaf5,mem_Icc,mem_Ico,abs_le]

def pick6 : Pick :=
  ⟨0.17, 0.16, 0.18, 0.05, 0.05,
   -4828383610410069/590295810358705651712, 6594711006351165/1152921504606846976⟩

theorem fit6 : pick6.Fits leaf6 := by
  constructor <;> norm_num [pick6,leaf6,mem_Icc,mem_Ico,abs_le]

def pick7 : Pick :=
  ⟨0.16, 0.16, 0.18, 0.05, 0.05,
   -7523261073440667/590295810358705651712, 8231859542892887/1152921504606846976⟩

theorem fit7 : pick7.Fits leaf7 := by
  constructor <;> norm_num [pick7,leaf7,mem_Icc,mem_Ico,abs_le]

def pick8 : Pick :=
  ⟨0.17, 0.16, 0.18, 0.05, 0.05,
   -5356226124032823/295147905179352825856, 306965350601573/36028797018963968⟩

theorem fit8 : pick8.Fits leaf8 := by
  constructor <;> norm_num [pick8,leaf8,mem_Icc,mem_Ico,abs_le]

def pick9 : Pick :=
  ⟨0.16, 0.16, 0.18, 0.05, 0.05,
   -3674606176878201/147573952589676412928, 2876539153994083/288230376151711744⟩

theorem fit9 : pick9.Fits leaf9 := by
  constructor <;> norm_num [pick9,leaf9,mem_Icc,mem_Ico,abs_le]

def pick10 : Pick :=
  ⟨0.16, 0.16, 0.16, 0.05, 0.05,
   -4710929501543945/147573952589676412928, 6514006501028685/576460752303423488⟩

theorem fit10 : pick10.Fits leaf10 := by
  constructor <;> norm_num [pick10,leaf10,mem_Icc,mem_Ico,abs_le]

def pick11 : Pick :=
  ⟨0.16, 0.16, 0.16, 0.05, 0.06,
   -3012877194768463/73786976294838206464, 920896051804719/72057594037927936⟩

theorem fit11 : pick11.Fits leaf11 := by
  constructor <;> norm_num [pick11,leaf11,mem_Icc,mem_Ico,abs_le]

def pick12 : Pick :=
  ⟨0.17, 0.16, 0.18, 0.16, 0.05,
   -7314001208668507/147573952589676412928, 8116567392432203/576460752303423488⟩

theorem fit12 : pick12.Fits leaf12 := by
  constructor <;> norm_num [pick12,leaf12,mem_Icc,mem_Ico,abs_le]

def selections : List (Leaf × Pick) :=
  [(leaf1,pick1),(leaf2,pick2),(leaf3,pick3),(leaf4,pick4),
    (leaf5,pick5),(leaf6,pick6),(leaf7,pick7),(leaf8,pick8),
    (leaf9,pick9),(leaf10,pick10),(leaf11,pick11),(leaf12,pick12)]

theorem selected {x : Leaf × Pick} (e : x ∈ selections) :
    x.1 ∈ boxes ∧ x.2.Fits x.1 := by
  simp only [selections,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by simp [boxes],fit1⟩
  · exact ⟨by simp [boxes],fit2⟩
  · exact ⟨by simp [boxes],fit3⟩
  · exact ⟨by simp [boxes],fit4⟩
  · exact ⟨by simp [boxes],fit5⟩
  · exact ⟨by simp [boxes],fit6⟩
  · exact ⟨by simp [boxes],fit7⟩
  · exact ⟨by simp [boxes],fit8⟩
  · exact ⟨by simp [boxes],fit9⟩
  · exact ⟨by simp [boxes],fit10⟩
  · exact ⟨by simp [boxes],fit11⟩
  · exact ⟨by simp [boxes],fit12⟩

end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.selected
