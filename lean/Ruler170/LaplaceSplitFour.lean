module

public import Ruler170.LaplaceSectors

/-! Successive linear bounds at the same complex point. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn SparseRulers

def west4Leaf : Leaf :=
  ⟨46000000000,
    [⟨⟨3,0,0⟩,0,-918664504803,255823753455,867400000000,953619560002,0,918664504803,255823753455,-116585917762,-145516418305⟩,
     ⟨⟨4,0,0⟩,0,163477206205,685529748148,7936400000000,704752320000,0,163477206205,685529748148,-3448105926802,3432460425298⟩,
     ⟨⟨18,2200,3200⟩,1205300000000,-1089678152773,515120969651,-740513044134,1205300000003,740514044134,1206,2411,-71784209994,449307659409⟩,
     ⟨⟨20,0,0⟩,0,107878705086,-154187790721,151100000000,188179940001,0,107878705086,154187790721,-6162320524,-52427503796⟩,
     ⟨⟨32,0,0⟩,0,19326914638,-48473259902,43400000000,52184160001,0,19326914638,48473259902,-2375184921,-13311373576⟩],
    [⟨2,40000000000,87900000000,26517918470⟩,
     ⟨4,1800000000,7500000000,2323790007⟩],
    -19504305663,-8213693579009⟩

def west4Code :=
  (plus (plus (plus (projCode data4.lx data4.ly 911000000000 (-412300000000) 30)
    (projCode data1.rx data1.ry (-814371572207) (-1704281863334) 11))
    (projCode data2.rx data2.ry 2691047665835 (-800075405041) 18))
    (projCode data3.rx data3.ry (-66487657945) 0 24))

theorem west4_issued : west4Leaf.issue library.read [⟨18,2200,3200⟩] 285397042367
    west4Code (flatPanel (.const 0)) = true := by decide +kernel

def east4Leaf : Leaf :=
  ⟨14301600000000,
    [⟨⟨3,0,0⟩,0,-1342000954204,273983351622,1246300000000,1369683700002,0,1342000954204,273983351622,-167513291800,-208807304776⟩,
     ⟨⟨4,0,0⟩,0,142077649792,1119863244788,13800000000000,1128839999999,0,142077649792,1119863244788,-5995648126338,5972563348338⟩,
     ⟨⟨18,3200,4200⟩,1230300000000,-1043417469013,-651857404154,-755872582094,1230299999997,755873582094,1231,2461,-73273140279,458627076905⟩,
     ⟨⟨31,0,0⟩,0,9111944208,10401757840,11100000000,13828380000,0,9111944208,10401757840,-167828967,-4139019984⟩],
    [⟨2,169600000000,196600000000,81661937278⟩,
     ⟨3,45700000000,79400000000,32993544823⟩,
     ⟨15,2900000000,3300000000,3788799282⟩],
    -44538534486330,-1946845284⟩

def east4Code :=
  (plus (plus (plus (projCode data4.lx data4.ly 182700000000 (-983200000000) 30)
    (projCode data1.rx data1.ry (-451531387019) (-2672380200413) 11))
    (projCode data2.rx data2.ry 3038255603858 715118070742 18))
    (projCode data3.rx data3.ry 313179487206 0 24))

theorem east4_issued : east4Leaf.issue library.read [⟨18,3200,4200⟩] 246878892913
    east4Code (flatPanel (.const 0)) = true := by decide +kernel

def first4Leaf : Leaf :=
  ⟨17549000000000,
    [⟨⟨3,0,0⟩,0,-10155930570494,2634304069007,9538200000000,10492020000014,0,10155930570494,2634304069007,-1282014988245,-1603290511763⟩,
     ⟨⟨18,0,2200⟩,25627500000000,11624534601834,22839416619915,-8138149781438,25627499999948,8138150781438,25628,51256,-788899881645,4937832340953⟩,
     ⟨⟨20,0,0⟩,0,-1405203959160,-4980298085359,4092000000000,5174743199993,0,1405203959160,4980298085359,-166884285799,-1469110776877⟩,
     ⟨⟨21,0,0⟩,0,-7919905540418,-7275164345242,9011400000000,10754204759973,0,7919905540418,7275164345242,-763679481226,-2444837508904⟩,
     ⟨⟨26,0,0⟩,0,596226428247,1190521448630,1068600000000,1331475599998,0,596226428247,1190521448630,-58781065459,-355973583940⟩,
     ⟨⟨27,0,0⟩,0,1211738431524,822429579839,1179700000000,1464479579997,0,1211738431524,822429579839,-68804634941,-385696602710⟩,
     ⟨⟨32,0,0⟩,0,-518967689807,-580952635829,622300000000,778995139998,0,518967689807,580952635829,-34057087017,-209729442045⟩,
     ⟨⟨33,0,0⟩,0,-60170502696,-23858102493,50200000000,64727880000,0,60170502696,23858102493,-1592286582,-19272745536⟩,
     ⟨⟨38,0,0⟩,0,98403045704,124821643277,124800000000,158945280000,0,98403045704,124821643277,-5626040341,-44982136811⟩],
    [⟨2,535600000000,3282100000000,592940597361⟩,
     ⟨3,590000000000,2396000000000,651223463950⟩,
     ⟨4,343900000000,1049200000000,379905188171⟩,
     ⟨5,74400000000,181700000000,82214597244⟩,
     ⟨8,5200000000,8800000000,6050454528⟩,
     ⟨9,18900000000,35700000000,24642585091⟩],
    -47467619998958,-42592451891⟩

def first4Code :=
  (plus (plus (projCode data4.lx data4.ly 988800000000 (-149400000000) 30)
    (projCode data1.rx data1.ry (-11789416303369) (-10972381304864) 11))
    (projCode data2.rx data2.ry 10731052054556 (-40879607371351) 18))

theorem first4_issued : first4Leaf.issue library.read [⟨18,0,2200⟩] 3866236517426
    first4Code (flatPanel (.const 0)) = true := by decide +kernel

def last4Leaf : Leaf :=
  ⟨191245900000000,
    [⟨⟨2,0,0⟩,0,-208391315279916,13479299416300,98169800000000,208826798560069,0,208391315279916,13479299416300,68176370456676,-179230461930958⟩,
     ⟨⟨4,0,0⟩,0,408083243233,4356659557472,45017800000000,4375730159999,0,408083243233,4356659557472,-19558760016077,19452429773189⟩,
     ⟨⟨5,0,0⟩,0,45379708030237,-889556191177,48731400000000,45388425960005,0,45379708030237,889556191177,-10726718687931,158023703142⟩,
     ⟨⟨14,0,0⟩,0,-6799186682860,1579744327705,5283300000000,6980295960008,0,6799186682860,1579744327705,-12744672560,-2292847083033⟩,
     ⟨⟨18,4200,6284⟩,27693900000000,13990894250099,-23899936721589,-9781165672258,27693900000062,9781166672258,27695,55389,-948171347104,5934734140855⟩,
     ⟨⟨31,0,0⟩,0,80861694618,3778655815374,2878100000000,3779520920000,0,80861694618,3778655815374,-43516085652,-1197300632384⟩,
     ⟨⟨38,0,0⟩,0,941965204921,-752428217269,946600000000,1205589760004,0,941965204921,752428217269,-42673155343,-341186624244⟩],
    [⟨1,1697000000000,734600000000,353074524711⟩,
     ⟨2,3005500000000,2607200000000,1251873763603⟩,
     ⟨3,3263000000000,4250500000000,2039807454148⟩,
     ⟨5,157700000000,341900000000,164191397460⟩],
    -441264504832980,-42006266886⟩

def last4Code :=
  (plus (plus (plus (projCode data4.lx data4.ly (-547400000000) (-836900000000) 30)
    (projCode data1.rx data1.ry 0 (-24375400437758) 11))
    (projCode data3.rx data3.ry 46908740746387 1021999743147 24))
    (leftCode (-2336182083774)))

theorem last4_issued : last4Leaf.issue library.read [⟨18,4200,6284⟩] 5746694140615
    last4Code (flatPanel (.const 0)) = true := by decide +kernel

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
include hf hc hL

theorem west4_price (h0 : Land μ ⟨18,2200,3200⟩) : 0.1905 ≤ plane 0.911 (-0.4123) (P μ (point b4)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := ((((Quote.front Laplace.ok4 (valid Laplace.ok4 data4_ok) limit4 (by decide) t 911000000000 (-412300000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t (-814371572207) (-1704281863334) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide) t 2691047665835 (-800075405041) (second_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t (-66487657945) 0 (third_split hf hc hL).2.le))
  have k := quoted_on hf hc h0.only west4_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem east4_price (h0 : Land μ ⟨18,3200,4200⟩) : 0.1312 ≤ plane 0.1827 (-0.9832) (P μ (point b4)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := ((((Quote.front Laplace.ok4 (valid Laplace.ok4 data4_ok) limit4 (by decide) t 182700000000 (-983200000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t (-451531387019) (-2672380200413) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide) t 3038255603858 715118070742 (second_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t 313179487206 0 (third_split hf hc hL).2.le))
  have k := quoted_on hf hc h0.only east4_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem first4_price (h0 : Land μ ⟨18,0,2200⟩) : 2.64 ≤ plane 0.9888 (-0.1494) (P μ (point b4)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := (((Quote.front Laplace.ok4 (valid Laplace.ok4 data4_ok) limit4 (by decide) t 988800000000 (-149400000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t (-11789416303369) (-10972381304864) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide) t 10731052054556 (-40879607371351) (second_split hf hc hL).2.le))
  have k := quoted_on hf hc h0.only first4_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem last4_price (h0 : Land μ ⟨18,4200,6284⟩) : 4.76 ≤ plane (-0.5474) (-0.8369) (P μ (point b4)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := ((((Quote.front Laplace.ok4 (valid Laplace.ok4 data4_ok) limit4 (by decide) t (-547400000000) (-836900000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t 0 (-24375400437758) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t 46908740746387 1021999743147 (third_split hf hc hL).2.le)).add
    (Quote.start hL (w := (-2336182083774)) (by decide)))
  have k := quoted_on hf hc h0.only last4_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem tone18 : Land μ ⟨18,2200,3200⟩ ∨ Land μ ⟨18,3200,4200⟩ := by
  obtain ⟨t,ht,k⟩ := cover hf hc (k := 18)
    (L := [⟨18,0,2200⟩,⟨18,2200,3200⟩,⟨18,3200,4200⟩,⟨18,4200,6284⟩]) (by decide)
  have h := left_norm hf hc Laplace.ok4.real
  simp at ht
  rcases ht with rfl|rfl|rfl|rfl
  · have a := (first4_price hf hc hL k).trans (plane_bound (M := 1.001)
      (by norm_num) (by norm_num) _)
    linarith only [a,h]
  · exact Or.inl k
  · exact Or.inr k
  · have a := (last4_price hf hc hL k).trans (plane_bound (M := 1.001)
      (by norm_num) (by norm_num) _)
    linarith only [a,h]

theorem west4_split (k : Land μ ⟨18,2200,3200⟩) :
    0.19 ≤ ‖P μ (point b4)‖ ∧ ‖Q μ (point b4)‖ ≤ 0.0455 := by
  have a := (west4_price hf hc hL k).trans (plane_bound (M := 1.001)
    (by norm_num) (by norm_num) _)
  have u : 0.19 ≤ ‖P μ (point b4)‖ := by linarith only [a]
  have z := (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (product4 hf hc)
  exact ⟨u,by linarith only [z]⟩

theorem fourth_split : 0.131 ≤ ‖P μ (point b4)‖ ∧ ‖Q μ (point b4)‖ ≤ 0.0659 := by
  rcases tone18 hf hc hL with k|k
  · have z := west4_split hf hc hL k
    exact ⟨le_trans (by norm_num) z.1,z.2.trans (by norm_num)⟩
  have a := (east4_price hf hc hL k).trans (plane_bound (M := 1.001)
    (by norm_num) (by norm_num) _)
  have u : 0.131 ≤ ‖P μ (point b4)‖ := by linarith only [a]
  have z := (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (product4 hf hc)
  exact ⟨u,by linarith only [z]⟩

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#print axioms west4_issued
#print axioms east4_issued
#print axioms first4_issued
#print axioms last4_issued
#check @tone18
#check @fourth_split
#print axioms tone18
#print axioms west4_split
#print axioms fourth_split
