module

public import Ruler170.TapFive

/-! Antidiagonales del vértice superior desde 1088. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def hiRise1088 : ℕ := 0x84f7e3e709ec5ec613d1edd4279640d84f1155709dec65213b6c644276004584ea501b09d14082139bc3e4272a12284e3942709c3cd361380e68426f469e84dce16b09b66c5613662dfc26bf0b284d637dd09a91dce134b9a0c2689f5784cf976f099be17e13312a84265528984c90015098eb7521316df342620a4084c271c309819f2e12fcb7ec25ec67684bbec6d097498fa12e2b47425b872584b570070967a4a212c8d4a42584c4784aefc83095ac20612af184425515d6
def hiFall1088 : ℕ := 0x80f2141f01e4cea203caea7c079870480f3619101e76a6a03d023d407a2e6980f4b0cd01ea09ca03d5646407ad6b580f601d901ecacca03daac3407b7fe880f754b501ef536a03dffb4407c2a0580f8a96301f1fdae03e551a407cd50c80f9ffe701f4aba203eaaf6407d80ff80fb584101f75d4603f0148407e2dde80fcb27701fa129e03f5811407edbab80fe0e8901fccbb203faf51c07f8a6880ff6c7b01ff8886040070a40803a168100cc4f0202491e0405f3bc080eab5

theorem hiRise1088_pair :
    Chunk (2^30) (minusEntry 71) 1088 48 hiRise1088 ∧
    Chunk (2^30) (plusEntry 71) 1088 48 hiFall1088 := by
  have P : check (2^30) (minusEntry 71) 1088 48 hiRise1088 = true ∧
      check (2^30) (plusEntry 71) 1088 48 hiFall1088 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def hiRise1136 : ℕ := 0x20051607c1baa192853e019b0a786a0a14e9a43c29c4eda8536d2fb0a6a11ba14ccfd74298bb3c852fae310a5bcd0e14b07de42952c84852893330a4d9bf21494256c291a2ab852181ef0a3f7e461477f3c428e1dac851a7a5b0a3173f2145be8bc28a9d7f85137c690a237cda14400424287221e850c880b0a1598e2142445bc283ab8285059d330a07c7f21408ad5c28039a584febbd709fa09f213ed3acc27ccc80
def hiFall1136 : ℕ := 0x2000dd67c04b784a80e56e4101cb7a32039830340732d8e80e6aa4701cdf31a039d23b4073cc3480e7e80101d06f6603a21e040746bb580e9276f01d2ef1e03a71f2c0750c1180ea689701d5724a03ac273c075ad4a80ebab7701d7f8ea03b1363c0764f6280ecf01701da830603b64c34076f25980ee367301dd10a203bb692c077963080ef7e9301dfa1c203c08d2c0783ae880f0c87501e2366a03c5b844078e084

theorem hiRise1136_pair :
    Chunk (2^30) (minusEntry 71) 1136 42 hiRise1136 ∧
    Chunk (2^30) (plusEntry 71) 1136 42 hiFall1136 := by
  have P : check (2^30) (minusEntry 71) 1136 42 hiRise1136 = true ∧
      check (2^30) (plusEntry 71) 1136 42 hiFall1136 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def hiMinus3 : ℕ :=
  (splice (2*2^30) 48 hiRise1088 hiRise1136)

theorem hiMinus3_ok : Chunk (2^30) (minusEntry 71) 1088 90 hiMinus3 :=
  (Chunk.join (n := 48) (m := 42) (s := 1088) (by decide) hiRise1088_pair.1 hiRise1136_pair.1)

def hiPlus3 : ℕ :=
  (splice (2*2^30) 48 hiFall1088 hiFall1136)

theorem hiPlus3_ok : Chunk (2^30) (plusEntry 71) 1088 90 hiPlus3 :=
  (Chunk.join (n := 48) (m := 42) (s := 1088) (by decide) hiRise1088_pair.2 hiRise1136_pair.2)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hiMinus3_ok
#check @Cubic.hiPlus3_ok
#print axioms Cubic.hiMinus3_ok
#print axioms Cubic.hiPlus3_ok
