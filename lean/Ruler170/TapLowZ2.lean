module

public import Ruler170.TapFive

/-! Antidiagonales del vértice inferior desde 384. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def loRise384 : ℕ := 0x815f638b02bca1ee0574fae40ae1667815b1b3b02b413fa0563e44c0abf43f8156d84102ab90b20552e31c0a9d4c581529aa502a3182e0541f77c0a7b7fe814e6271029aaa7a053121840a59ded814a2fad029247aa0520615c0a386978146025f0289efd2050fb7240a172018141da930281a2fa04ff22fc09f602d813db84f0279613a04eea50c09d512181399b9b02712a9e04de3d6c09b44e0813584810268ff3204cdec340993b6d813173050260df0e04bdb19409734ce
def loFall384 : ℕ := 0x81ba356d0374163206e7809c0dcda4981b9885f0372b71606e4b8540dc7ffe81b8d145037143d206e1c7ac0dc20a581b81007036fbc3e06deae540dbbc3381b74493036e203606db6bfc0db529e81b66ed5036c6f8e06d800540dae3dd81b58eb9036aaa2606d46b0c0da6fe681b4a42f0368cfce06d0abdc0d9f6af81b3af1d0366e06606ccc27c0d9782f81b2af770364dbc606c8ae940d8f45d81b1a5250362c1ca06c46fdc0d86b2e81b090170360924606c0060c0d7dc9a

theorem loRise384_pair :
    Chunk (2^30) (minusEntry (-48)) 384 48 loRise384 ∧
    Chunk (2^30) (plusEntry (-48)) 384 48 loFall384 := by
  have P : check (2^30) (minusEntry (-48)) 384 48 loRise384 = true ∧
      check (2^30) (plusEntry (-48)) 384 48 loFall384 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise432 : ℕ := 0x819459f30326704606485a8c0c87ab7818fd489031d67e206364e9c0c639d6818b53ff03146942062456440c3fb688186d85f030b747e061271ac0c1bf74818261b5030289a60600a0fc0bf85fe817df00b02f9a8d205eee45c0bd4f0b8179836902f0d21605dd3bfc0bb1aa181751bdb02e8058605cba7f40b8e8c58170b96902df433605ba287c0b6b97a816c5c1f02d68b3a05a8bdac0b48cc78168040502cddda2059767bc0b262b08163b12702c53a82058626bc0b03b39
def loFall432 : ℕ := 0x81bf5e9d037ea19e06fd09c40df99c081bf2401037e27de06fc0d2c0df790a81bee04d037d9be606faec140df53c181be936f037cfd8a06f9a6240df29db81be3d4f037c4ca606f83b040defb4b81bdddd9037b890606f6aa5c0dec80a81bd74f9037ab28a06f4f3e40de900a81bd02990379c90606f3174c0de534481bc86a50378cc4a06f1142c0de11ab81bc01070377bc3606eeea4c0ddcb3681bb71ad0376989a06ec99440dd7fdb81bad87f0375615206ea20d40dd2f90

theorem loRise432_pair :
    Chunk (2^30) (minusEntry (-48)) 432 48 loRise432 ∧
    Chunk (2^30) (plusEntry (-48)) 432 48 loFall432 := by
  have P : check (2^30) (minusEntry (-48)) 432 48 loRise432 = true ∧
      check (2^30) (plusEntry (-48)) 432 48 loFall432 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise480 : ℕ := 0x81cc07550395af9e0726a2340e43cc881c74ad9038c38ce0713b8e40e1e02981c292b10382caae0700e10c0df85ba81bddeed0379655a06ee1ad40dd2d8181b92f99037008ea06db666c0dad78381b484bd0366b57606c8c4040d883c881afde69035d6b1206b633cc0d6325381ab3ca5035429da06a3b5fc0d3e32c81a69f7f034af1e206914aac0d1965881a207030341c33e067ef21c0cf4bdd819d733b03389e0e066cac740cd03c08198e431032f825e065a79e40cabe07
def loFall480 : ℕ := 0x81bf7775037f066206fe39b40dfcc9381bfa361037f5a3206fed9440dfdf8281bfc737037f9dce06ff58540dfee5f81bfe2e5037fd10e06ffb6940dff91e81bff651037ff3c206fff3a40dfffb681c00169038005be07000f340e0021a81c00415038006da070008f40e0004181bffe41037ff6ea06ffe07c0dffa2081bfefd7037fd5c206ff95840dfefab81bfd8bf037fa33a06ff27b40dfe0d881bfb8e7037f5f2206fe96b40dfcd9c81bf9039037f095206fde2240dfb5ed

theorem loRise480_pair :
    Chunk (2^30) (minusEntry (-48)) 480 48 loRise480 ∧
    Chunk (2^30) (plusEntry (-48)) 480 48 loFall480 := by
  have P : check (2^30) (minusEntry (-48)) 480 48 loRise480 = true ∧
      check (2^30) (plusEntry (-48)) 480 48 loFall480 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise528 : ℕ := 0x82061d830409c402080e9ae410135d6820130dd03ffec9207faefbc0fec0e981fc47f103f61c9a07e7539c0fc4ddd81f762cf03ec543e07d3c6b40f9dcbb81f2818103e2939207c0493c0f76d8981eda41703d8dab207acdb6c0f5004e81e8ca9d03cf29be07997d7c0f2951081e3f52103c580c607862f9c0f02bd581df23b103bbdfee0772f1fc0edc4a481da565703b2474a075fc4dc0eb5f8581d58d2103a8b6f6074ca85c0e8fc7c81d0c81d039f2f0a07399cc40e69b90
def loFall528 : ℕ := 0x81bb116b0376673e06ed558c0ddbb5c81bb979d0377701e06ef60440ddfbd081bc16bf03786ada06f14e940de38b681bc8ec10379574206f320340de720281bcff89037a352e06f4d4bc0dea7a981bd6901037b046e06f66be40ded9a181bdcb15037bc4de06f7e5440df07dd81be25ad037c764a06f940940df325481be78b5037d188a06fa7d6c0df58fb81bec417037dab7206fb9b840df7bc681bf07bb037e2ed606fc9a7c0df9aaa81bf438d037ea28a06fd79fc0dfb59d

theorem loRise528_pair :
    Chunk (2^30) (minusEntry (-48)) 528 48 loRise528 ∧
    Chunk (2^30) (plusEntry (-48)) 528 48 loFall528 := by
  have P : check (2^30) (minusEntry (-48)) 528 48 loRise528 = true ∧
      check (2^30) (plusEntry (-48)) 528 48 loFall528 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise576 : ℕ := 0x824244610481fda208fee5c411f3a20823d2f410477d4e608ea975c11cb0b582381d31046db25208d6554c11a28d882330e3f0463960608c21fdc117a28f822e027b0459801608adf73c1151de38228f9f5044f70aa0899dbac1129adb8223f4b7044567da0885cd64110197d821ef2d3043b65c20871cc9c10d99d18219f45504316a82085dd98c10b1bde8214f94f042776320849f46c1089faa821001c9041d88ee08361d74106253e820b0dd70413a2d6082254e4103aca0
def loFall576 : ℕ := 0x81b2c04d0365ebca06ccac740d9affa81b3946f0367910e06cff0fc0da17ca81b4628903692a3a06d31d3c0da7c8e81b52a89036ab72206d630dc0dade3b81b5ec55036c379a06d92b840db3cc881b6a7d9036dab7a06dc0ce40db982881b75cff036f129206ded4a40dbf05181b80bb303706cb606e182640dc453781b8b3db0371b9be06e415dc0dc96d181b955650372f97a06e68e9c0dce51381b9f03b03742bc206e8ec640dd2ff281ba84430375506606eb2ed40dd7763

theorem loRise576_pair :
    Chunk (2^30) (minusEntry (-48)) 576 48 loRise576 ∧
    Chunk (2^30) (plusEntry (-48)) 576 48 loFall576 := by
  have P : check (2^30) (minusEntry (-48)) 576 48 loRise576 = true ∧
      check (2^30) (plusEntry (-48)) 576 48 loFall576 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise624 : ℕ := 0x82801b8304fd9bf209f6024c13e19a9827ae63704f3328609e131cc13b7fe48275b34504e8cdd209cc6acc138e752827082bd04de6dfa09b7ad941364ffa826b54ad04d4131e09a2fa5c133b9e58266292704c9bd56098e516c13125198261003704bf6cca0979b2f412e91a0825bd9ef04b5219209651f3412bff7f8256b65d04aadbce095096741296ebf8251959104a09b9a093c18e4126df68824c77990496611a0927a6c4124518182475c83048c2c660913404c121c511
def loFall624 : ℕ := 0x81a71733034eba4a069e8b1c0d3f40c81a82d1b0350e39e06a2d8bc0d47d2081a93dff035302da06a712240d503a881aa49c7035517d606ab36ec0d5879b81ab505f0357226606af46c40d608ed81ac51b10359225e06b341640d6879581ad4da7035b179a06b726640d7038781ae442d035d01e606baf5840d77cb981af352f035ee11e06beae5c0d7f32181b020950360b51606c2509c0d866b281b1064903627da206c5dbec0d8d76481b1e63903643a9606c94ffc0d9452a

theorem loRise624_pair :
    Chunk (2^30) (minusEntry (-48)) 624 48 loRise624 ∧
    Chunk (2^30) (plusEntry (-48)) 624 48 loFall624 := by
  have P : check (2^30) (minusEntry (-48)) 624 48 loRise624 = true ∧
      check (2^30) (plusEntry (-48)) 624 48 loFall624 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise672 : ℕ := 0x82bf3c25057bd1a60af2566415da13c82b9ef71057139060add26c415afb7b82b4a4570566a3a60ac7fda4158568d82af5ae9055c11a20ab2db5c155b27b82aa13350551831e0a9dc01c1530f4d82a4cd4f0546f83a0a88ac2c1506d0c829f8943053c711a0a739fd414dcbbe829a47230531edd60a5e9b4414b2b6c829506ff05276e920a499ec41488c1e828fc8e9051cf36a0a34aa94145eddb828a8ceb05127c860a1fbef414350ac8285531b050809fe0a0adc1c140b499
def loFall672 : ℕ := 0x8198a5d70331f2620665312c0cccf928199f1bf0334882e066a58bc0cd7402819b3997033715d2066f6fdc0ce1661819c7d4b03399b22067476440ceb6a7819dbcc7033c17f606796ba40cf54c9819ef7f7033e8c26067e4fac0cff0bd81a02ec50340f78e068322040d08a7a81a1611f03435a020687e2640d121f481a28eef0345b356068c90740d1b72181a3b8210348036206912bdc0d249f881a4dc9f034a4a020695b4540d2da6e81a5fc57034c8706069a29840d36878

theorem loRise672_pair :
    Chunk (2^30) (minusEntry (-48)) 672 48 loRise672 ∧
    Chunk (2^30) (plusEntry (-48)) 672 48 loFall672 := by
  have P : check (2^30) (minusEntry (-48)) 672 48 loRise672 = true ∧
      check (2^30) (plusEntry (-48)) 672 48 loFall672 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loRise720 : ℕ := 0x82ff399d05fbc5b20bf2308c17d9abb82f9ded705f1108a0bdcc70417aeda482f484df05e65d060bc760d417840fa82ef2bc505dbab460bb1fe4417594c782e9d39b05d0fb720b9c9f94172e91182e47c7305c64da60b8745141703de382df265d05bba20a0b71eefc16d934582d9d16b05b0f8be0b5c9d9416ae94082d47daf05a651e60b47512c1683fdb82cf2b39059bada20b3209f4165972082c9da1b05910c120b1cc844162ef1782c48a6305866d5e0b078c5416047c8
def loFall720 : ℕ := 0x8187f54b0310a69a0622c46c0c4875b81896c23031392b2062899740c54197818adfcd0316786a062e61ac0c5fa35818c50370319579a06341cbc0c6b12d818dbd51031c30220639ca640c76675818f2705031f01d2063f6a540c81a0481908d450321cc8e0644fc440c8cbd08191eff90324902e064a7fec0c97bd181934f1103274c8a064ff4f40ca29fc8194aa7b032a017e06555b1c0cad64881960221032caee2065ab20c0cb80ac819755ef032f5492065ff9840cc291d

theorem loRise720_pair :
    Chunk (2^30) (minusEntry (-48)) 720 48 loRise720 ∧
    Chunk (2^30) (plusEntry (-48)) 720 48 loFall720 := by
  have P : check (2^30) (minusEntry (-48)) 720 48 loRise720 = true ∧
      check (2^30) (plusEntry (-48)) 720 48 loFall720 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

def loMinus2 : ℕ :=
  (splice (2*2^30) 192 (splice (2*2^30) 96 (splice (2*2^30) 48 loRise384 loRise432) (splice (2*2^30) 48 loRise480 loRise528)) (splice (2*2^30) 96 (splice (2*2^30) 48 loRise576 loRise624) (splice (2*2^30) 48 loRise672 loRise720)))

theorem loMinus2_ok : Chunk (2^30) (minusEntry (-48)) 384 384 loMinus2 :=
  (Chunk.join (n := 192) (m := 192) (s := 384) (by decide) (Chunk.join (n := 96) (m := 96) (s := 384) (by decide) (Chunk.join (n := 48) (m := 48) (s := 384) (by decide) loRise384_pair.1 loRise432_pair.1) (Chunk.join (n := 48) (m := 48) (s := 480) (by decide) loRise480_pair.1 loRise528_pair.1)) (Chunk.join (n := 96) (m := 96) (s := 576) (by decide) (Chunk.join (n := 48) (m := 48) (s := 576) (by decide) loRise576_pair.1 loRise624_pair.1) (Chunk.join (n := 48) (m := 48) (s := 672) (by decide) loRise672_pair.1 loRise720_pair.1)))

def loPlus2 : ℕ :=
  (splice (2*2^30) 192 (splice (2*2^30) 96 (splice (2*2^30) 48 loFall384 loFall432) (splice (2*2^30) 48 loFall480 loFall528)) (splice (2*2^30) 96 (splice (2*2^30) 48 loFall576 loFall624) (splice (2*2^30) 48 loFall672 loFall720)))

theorem loPlus2_ok : Chunk (2^30) (plusEntry (-48)) 384 384 loPlus2 :=
  (Chunk.join (n := 192) (m := 192) (s := 384) (by decide) (Chunk.join (n := 96) (m := 96) (s := 384) (by decide) (Chunk.join (n := 48) (m := 48) (s := 384) (by decide) loRise384_pair.2 loRise432_pair.2) (Chunk.join (n := 48) (m := 48) (s := 480) (by decide) loRise480_pair.2 loRise528_pair.2)) (Chunk.join (n := 96) (m := 96) (s := 576) (by decide) (Chunk.join (n := 48) (m := 48) (s := 576) (by decide) loRise576_pair.2 loRise624_pair.2) (Chunk.join (n := 48) (m := 48) (s := 672) (by decide) loRise672_pair.2 loRise720_pair.2)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.loMinus2_ok
#check @Cubic.loPlus2_ok
#print axioms Cubic.loMinus2_ok
#print axioms Cubic.loPlus2_ok
