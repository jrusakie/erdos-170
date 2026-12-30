module

public import Ruler170.TapFive

/-! Antidiagonales del vértice inferior desde 784. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def loRise784 : ℕ := 0x83551a5906a785b20d49ad4c1a889e3834fbc37069cc9420d34341c1a5dab4834a5dc506920c3a0d1eb9cc1a32b628344ff1306874ebe0d093e9c1a07bf7833fa033067c90ee0cf3c2e419dcc7c833a41390671d2f20cde46e419b1cfb8334e237066714ee0cc8cadc1986d7c832f833d065c57020cb34f24195be08832a245d065199560c9dd3f41930ea98324c5ab0646dc120c8859a41905f67831f6739063c1f4e0c72e07418db04b831a09170631633a0c5d68a418b015e
def loFall784 : ℕ := 0x816f109302def1b205bf83f40b8247f8170b0e102e2314205c601040b8f3de81724f1702e56c9e05cc758c0b9c22a8173eb2302e8a39a05d2e1540ba8f5b817584f502ebd61e05d944140bb5b6a81771c7f02ef040605df9d840bc264d8178b1ad02f22d2e05e5ed740bceffc817a446f02f5517a05ec338c0bdb870817bd4b502f870c205f26f940be7f9e817d626d02fb8ae605f8a13c0bf4580817eed8702fe9fc605fec84c0c00a0c818075f10301af3e0604e47c0c0cd39

theorem loRise784_pair :
    Chunk (2^30) (minusEntry (-48)) 784 48 loRise784 ∧
    Chunk (2^30) (plusEntry (-48)) 784 48 loFall784 := by
  have P : check (2^30) (minusEntry (-48)) 784 48 loRise784 = true ∧
      check (2^30) (plusEntry (-48)) 784 48 loFall784 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise832 : ℕ := 0x839551270727f82a0e4a9bb41c8a8d9838ffc65071d4e0a0e35464c1c5fe06838aa6770712a19e0e1fec541c352a583854f6f0707f3060e0a8e1c1c0a6bd837ff75f06fd426a0df52bec1bdfa58837a9e5b06f28fea0ddfc6041bb4d808375447106e7dbae0dca5cbc1b8a03c836fe9b906dd25d60db4f04c1b5f297836a8e4106d26e8e0d9f810c1b3449a8365321b06c7b5f20d8a0f3c1b0964c835fd55d06bcfc2e0d749b241ade7b9835a781506b241620d5f25141ab38e8
def loFall832 : ℕ := 0x815affe502b6da5e056f69940ae23c3815cb49102ba430e057639940aefd97815e67e102bda8f6057d03fc0afd6b5816019c102c10bfe0583c88c0b0af188161ca2502c46c02058a870c0b186b6816378fd02c7c8e605913f3c0b25d898165263b02cb228e0597f0e40b333888166d1cd02ce78da059e9bcc0b408ad81687ba702d1cbae05a53fa40b4dcef816a23b702d51ae205abdc3c0b5b046816bc9ef02d8666205b2714c0b682ac816d6e3d02dbae0605b8fea40b75417

theorem loRise832_pair :
    Chunk (2^30) (minusEntry (-48)) 832 48 loRise832 ∧
    Chunk (2^30) (plusEntry (-48)) 832 48 loFall832 := by
  have P : check (2^30) (minusEntry (-48)) 832 48 loRise832 = true ∧
      check (2^30) (plusEntry (-48)) 832 48 loFall832 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise880 : ℕ := 0x83d4d54707a70a560f48d3ac1e8724683cf940d079c86de0f33cabc1e5d0e783ca50d10791ff660f1eb9dc1e32e8e83c50ba50787741a0f09a1641e08b4383bfc497077ce5160ef4818c1dde70f83ba7bbd077252820edf5aa41db41fa83b531270767bc7e0eca2cf41d89c0f83afe4e9075d232e0eb4f8bc1d5f55583aa9711075286ba0e9fbe441d34dd683a547b30747e7420e8a7ddc1d0a59b839ff6e1073d44e60e7537c41cdfcac839aa4ad07329fd20e5fec4c1cb5313
def loFall880 : ℕ := 0x81463111028d42aa051c46440a3c0df8147f1e30290c3fa052348240a4a1048149b1ff029443ce052a470c0a580c9814b71550297c212053142c40a66025814d2fd7029b3eaa05383b140a73f13814eed7b029eb97e053f2fcc0a81d8c8150aa2f02a2326a054620b40a8fb89815265e902a5a95e054d0d8c0a9d9038154209902a91e360553f6240aab5f38155da3302ac90d6055ada440ab9252815792a502b001260561b9b40ac6e19815949e702b36f0a0568943c0ad4941

theorem loRise880_pair :
    Chunk (2^30) (minusEntry (-48)) 880 48 loRise880 ∧
    Chunk (2^30) (plusEntry (-48)) 880 48 loFall880 := by
  have P : check (2^30) (minusEntry (-48)) 880 48 loRise880 = true ∧
      check (2^30) (plusEntry (-48)) 880 48 loFall880 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise928 : ℕ := 0x8415e853082902ba104c6b8c208da7184104f5f081dd4aa1036171c20610d8840abe170812b5ea101fe13c2034b118405346f0807a66a1009c9d4200891683ffb25d07fca60e0ff3d0a41fdcae283fa37d707f1b4c60fddf59c1fb107083f4c4d307e6d27e0fc8387c1f859bb83ef594707dbff1a0fb2992c1f5a6be83e9f52707d13a8e0f9d17741f2f77483e4986b07c684da0f87bdb41f0502b83df516f07bc04c60f72cccc1edb1f083da146d07b189ae0f5dd47c1eb12a1
def loFall928 : ℕ := 0x8131cd1f02646c6a04ca7dc40998468813372570267b7fe04d1172c09a57de813519d3026b081a04d7b9ac09b2c778136c397026e5cc604de654c09c023481386fa50271b60604e51a2409cd918813a1dff027513e604ebd82c09db124813bcead0278766a04f29f8409e8a5a813d81ad027bdd9604f9703409f64ba813f3705027f497205004a440a040488140eeb70282ba0a0507312c0a11e6b8142ad7702863c16050e3a5c0a1ff8c81446f930289c0020515419c0a2e060

theorem loRise928_pair :
    Chunk (2^30) (minusEntry (-48)) 928 48 loRise928 ∧
    Chunk (2^30) (plusEntry (-48)) 928 48 loFall928 := by
  have P : check (2^30) (minusEntry (-48)) 928 48 loRise928 = true ∧
      check (2^30) (plusEntry (-48)) 928 48 loFall928 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise976 : ℕ := 0x845b792708b3f4a61161effc22b7f18845580e508a80836114a1f542288608844f90d1089c2c2211326f4c225910b8449a8dd0890604a111adfbc222a01c8443c9030884a49e1103706c21fb333843df1350878f90210ec213c21cca4d84382167086d5d6610d4f1f4219e563843259910861d1b210bde27c2170471842c99a5085655ca10a6f29421427708426e19b084ae9a21090221c2114e5b84213165083f8d22107970e420e792d841b88fb0834402e1062debc20ba7e1
def loFall976 : ℕ := 0x811ebaeb023e3aea047e008408ff177812045df024151de0484308c090b7bc8121d2f102446d16048a69240917f138123622702478c960490aa44092477c8124f383024ab0620496f40409310f981268709024dd882049d466c093db8c81281cb9025104fa04a3a18c094a7368129b499025435d204aa056c09573f8812b4eab02576b0e04b0721c09641d4812ceaf1025aa4b604b6e7a409710cc812e896f025de2ce04bd660c097e0e181302a270261255e04c3ed6c098b215

theorem loRise976_pair :
    Chunk (2^30) (minusEntry (-48)) 976 48 loRise976 ∧
    Chunk (2^30) (plusEntry (-48)) 976 48 loFall976 := by
  have P : check (2^30) (minusEntry (-48)) 976 48 loRise976 = true ∧
      check (2^30) (plusEntry (-48)) 976 48 loFall976 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise1024 : ℕ := 0x84a5aa7f094824661289e9cc250719f849f4c97093b6cf21270839c24d45f08498f767092ec6ee1257404424a1e9a8492aae50922323a123e1f84246fb96848c67030915aec61225212c243dcde84862bb709093c76120c4514240c26c847ff8f508fcdb3211f38b0c23dac3b8479ceb108f08ae211daf2ec23a9a448473acdf08e44b7611c27c742378c82846d937308d81cce11aa278423482ef8467826308cbfeda1191f3ec2317d86846179a308bff17e1179e17422e7c40
def loFall1024 : ℕ := 0x810cd931021a6b2e0436486c086f75f810e4b83021d50ce043c15ac087b147810fbfd302203a6e0441eaec0886c2f81113623022328120447c83408928198112ae79022619ba044dad94089e505811428d302290f7604539b0c08aa2f68115a537022c0942045990b408b61ec811723a7022f072a045f8e8c08c21e98118a4250232092e046594ac08ce2ef811a26b502350f56046ba31408da4fe811bab59023819aa0471b9cc08e6819811d3215023b282e0477d8f408f2c41

theorem loRise1024_pair :
    Chunk (2^30) (minusEntry (-48)) 1024 48 loRise1024 ∧
    Chunk (2^30) (plusEntry (-48)) 1024 48 loFall1024 := by
  have P : check (2^30) (minusEntry (-48)) 1024 48 loRise1024 = true ∧
      check (2^30) (plusEntry (-48)) 1024 48 loFall1024 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise1072 : ℕ := 0x84f4cb2109e62f5a13c59334277d94184ee00cf09d89f5e13aa7c94274779684e73fcb09cb21fa138f8b0c2711a8d84e0880909bdb7121374be6c26dc22084d9d97909b05e8a135a168426a6e4884d3341309a3184a133f93242671eff84cc97c70995e43e1325341c263d43f84c604890988c246130af92c2608e0284bf7a4d097bb24a12f0e23425d4c4184b8f907096eb43612d6eef425a0ef684b280ab0961c7ee12bd1f44256d61c84ac112d0954ed5a12a372f4253a1ab
def loFall1072 : ℕ := 0x80fc14f501f8d72e03f3095407e8c9980fd702f01fb8e8e03f879fc07f3ae980fecd4701fe49ae03fdf21c07fea2981002c3f02010892040371c40809a5b81018d1b0203cb3a0408f8fc0814b7f8102efdd020691b2040e87d4081fd978104548702095bfe04141e54082b0a48105bb1d020c2a1e0419bc8408364a8810723a1020efc1e041f627408419a581088e150211d2020425102c084cf9a8109fa7d0214abca042ac5b4085868a810b68db021789820430831c0863e76

theorem loRise1072_pair :
    Chunk (2^30) (minusEntry (-48)) 1072 48 loRise1072 ∧
    Chunk (2^30) (plusEntry (-48)) 1072 48 loFall1072 := by
  have P : check (2^30) (minusEntry (-48)) 1072 48 loRise1072 = true ∧
      check (2^30) (plusEntry (-48)) 1072 48 loFall1072 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise1120 : ℕ := 0x85492f130a8ebd5215163b742a1dfd88541f1230a80466a14f9579429e4499853abd1f0a71e35214dc9b4429aae4b853392f90a6393f214c006542971ce7852c72a50a55582e14a39894293906785255c130a472fea148751c429008c3851e4f390a391b0a146b31ac28c85f585174c050a2b1976144f381c28907f78510526f0a1d2b12143364e42858ec1850962670a0f4fc21417b7cc2821a4e85027bdf0a01877213fc309c27eaa9784fb9ecd09f3d20213e0cf2c27b3f95
def loFall1120 : ℕ := 0x80ec5c6701d95b4203b3fbdc076a83580eda1f901dbe74603b915a40774ba680eee94b01de76ce03be3674077eff880f0326101e109da03c35e54078952c80f17d3b01e3a07203c88d4c0793b4480f2c9dd01e63a9a03cdc364079e24180f4184901e8d85a03d300b407a8a2480f5688301eb79b203d8453407b32ee80f6ba8b01ee1eaa03dd90f407bdca180f80e6501f0c74a03e2e40407c873d80f9641301f3738e03e83e6407d32c480fabb9701f6238603eda02c07ddf38

theorem loRise1120_pair :
    Chunk (2^30) (minusEntry (-48)) 1120 48 loRise1120 ∧
    Chunk (2^30) (plusEntry (-48)) 1120 48 loFall1120 := by
  have P : check (2^30) (minusEntry (-48)) 1120 48 loRise1120 = true ∧
      check (2^30) (plusEntry (-48)) 1120 48 loFall1120 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise1168 : ℕ := 0x20052f0ac1c322378557c8ed0aabe6fe15507acc2a92543855076fd0a9d48221533471c2a5800e
def loFall1168 : ℕ := 0x2000e1a8c04ceb6980e9d67b01d44dae03a9dd3c07563f180eb189301d6d2be03aee91407605a4

theorem loRise1168_pair :
    Chunk (2^30) (minusEntry (-48)) 1168 10 loRise1168 ∧
    Chunk (2^30) (plusEntry (-48)) 1168 10 loFall1168 := by
  have P : check (2^30) (minusEntry (-48)) 1168 10 loRise1168 = true ∧
      check (2^30) (plusEntry (-48)) 1168 10 loFall1168 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loMinus3 : ℕ :=
  (splice (2*2^30) 192 (splice (2*2^30) 96 (splice (2*2^30) 48 loRise784 loRise832) (splice (2*2^30) 48 loRise880 loRise928)) (splice (2*2^30) 96 (splice (2*2^30) 48 loRise976 loRise1024) (splice (2*2^30) 48 loRise1072 (splice (2*2^30) 48 loRise1120 loRise1168))))

theorem loMinus3_ok : Chunk (2^30) (minusEntry (-48)) 784 394 loMinus3 :=
  (Chunk.join (n := 192) (m := 202) (s := 784) (by decide) (Chunk.join (n := 96) (m := 96) (s := 784) (by decide) (Chunk.join (n := 48) (m := 48) (s := 784) (by decide) loRise784_pair.1 loRise832_pair.1) (Chunk.join (n := 48) (m := 48) (s := 880) (by decide) loRise880_pair.1 loRise928_pair.1)) (Chunk.join (n := 96) (m := 106) (s := 976) (by decide) (Chunk.join (n := 48) (m := 48) (s := 976) (by decide) loRise976_pair.1 loRise1024_pair.1) (Chunk.join (n := 48) (m := 58) (s := 1072) (by decide) loRise1072_pair.1 (Chunk.join (n := 48) (m := 10) (s := 1120) (by decide) loRise1120_pair.1 loRise1168_pair.1))))

def loPlus3 : ℕ :=
  (splice (2*2^30) 192 (splice (2*2^30) 96 (splice (2*2^30) 48 loFall784 loFall832) (splice (2*2^30) 48 loFall880 loFall928)) (splice (2*2^30) 96 (splice (2*2^30) 48 loFall976 loFall1024) (splice (2*2^30) 48 loFall1072 (splice (2*2^30) 48 loFall1120 loFall1168))))

theorem loPlus3_ok : Chunk (2^30) (plusEntry (-48)) 784 394 loPlus3 :=
  (Chunk.join (n := 192) (m := 202) (s := 784) (by decide) (Chunk.join (n := 96) (m := 96) (s := 784) (by decide) (Chunk.join (n := 48) (m := 48) (s := 784) (by decide) loRise784_pair.2 loRise832_pair.2) (Chunk.join (n := 48) (m := 48) (s := 880) (by decide) loRise880_pair.2 loRise928_pair.2)) (Chunk.join (n := 96) (m := 106) (s := 976) (by decide) (Chunk.join (n := 48) (m := 48) (s := 976) (by decide) loRise976_pair.2 loRise1024_pair.2) (Chunk.join (n := 48) (m := 58) (s := 1072) (by decide) loRise1072_pair.2 (Chunk.join (n := 48) (m := 10) (s := 1120) (by decide) loRise1120_pair.2 loRise1168_pair.2))))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.loMinus3_ok
#check @Cubic.loPlus3_ok
#print axioms Cubic.loMinus3_ok
#print axioms Cubic.loPlus3_ok
