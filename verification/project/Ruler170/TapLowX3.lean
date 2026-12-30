module

public import Ruler170.TapFive

/-! Retardos del vértice inferior desde 960. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def loX960 : ℕ := 0x7d43ae46fa85ef09f50908e3ea0c7317d40dc04fa80563df4fdeecbe9f66e17d3e2150fa7aecbdf4f333b3e9e127d7d3b7e8efa75b34df4e8d913e9cca367d38f41cfa70aaadf4dee07be9b8e3a7d36825afa6bd3a1f4d54b63e9a5ebb7d3429a8fa672ee5f4cc1b53e993be87d31ea66fa62bd39f4c351bbe9825f17d2fc4f6fa5e7f5df4baf02be971d067d2db9b6fa5a7611f4b2f81be9621577d2bc906fa56a215f4ab6b03e9533147d29f344fa530429f4a44a6be94526d

theorem loX960_ok : Chunk (2^30) (xiEntry (-48)) 960 48 loX960 :=
  checked (by decide +kernel)

def loX1008 : ℕ := 0x7d6c28b6fad666a9f5a8fc73eb4a6087d685a30faced301f599e7fbeb2c5d77d649e92fac76555f58b1fe3eb0ef3f7d60f63cfac01e6df57ca5b3eaf226f7d5d6190fab8ff09f56e7aebead5f997d59e0f2fab207edf560a113eaba6ee7d5674c0faab39e1f55319bbea9f89f7d531d5efaa495a5f545e66bea854dc7d4fdb2efa9e1bfdf53908abea6bbd87d4cae96fa97cdb9f52c820bea52dc57d4997f8fa91ab95f5205413ea3aad47d4697b8fa8bb669f514807bea2333d

theorem loX1008_ok : Chunk (2^30) (xiEntry (-48)) 1008 48 loX1008 :=
  checked (by decide +kernel)

def loX1056 : ℕ := 0x7d9f11d6fb3bd6c9f6731763ecdd0987d9a7d6efb32b529f660e28becb8bce7d95f782fb29b0a9f64ee85bec94e647d91806cfb20ca09f63d2a43ec718897d8d188cfb1801fdf62ba9b3ec4ea6a7d88c03cfb0f5941f61a681bec2c4377d8477dafb06d091f60966fbec0a61e7d803fc4fafe68a9f5f8a7cbebe904f7d7c1858faf62245f5e82bfbebc82f77d7801f4faedfe21f5d7f513eba7e487d73fcf8fae5fcf9f5c80483eb882717d7009c4fade1f95f5b85bcbeb68fa1

theorem loX1056_ok : Chunk (2^30) (xiEntry (-48)) 1056 48 loX1056 :=
  checked (by decide +kernel)

def loX1104 : ℕ := 0x7dd9eff6fbb14a9df75d6d23eeb08f27dd4c922fba70211f748e64bee879627dcfaca0fb9cce4df7348963ee5ef1c7dca9ac4fb92b005f72057c3ee36a487dc593e6fb88a7e1f70c52c3ee0eb157dc0985cfb7eb691f6f87bcbede71ac7dbba87efb74dcc5f6e4d42bedbfe3a7db6c4a4fb6b1b31f6d15d53ed990ec7db1ed26fb617281f6be189bed729ee7dad2260fb57e36df6ab077bed4c96c7da864aafb4e6ea1f6982b43ed26f957da3b45cfb4514ddf685856bed01c94

theorem loX1104_ok : Chunk (2^30) (xiEntry (-48)) 1104 48 loX1104 :=
  checked (by decide +kernel)

def loX1152 : ℕ := 0x7e1a6e9cfc321781f85ea523f0b239a7e14e586fc27087df8488d83f0861757e0f62defc1c0681f832903bf05a2a57e09e6f8fc111229f81cae93f02e7547e047220fc062c1df806e9d3f002fa97dff04aafbfb54f9f7f14333efd7bcd7df99ee6fbf08d65f7dbbc03efacbe87df44124fbe5d5fdf7c65583ef820247deeebbafbdb2f71f7b11103ef578ab7de99efafbd09a5df79befd3ef2d5a57de45b36fbc6176df786f33bef0373e7ddf20c4fbbba749f7721c8beed9d9e

theorem loX1152_ok : Chunk (2^30) (xiEntry (-48)) 1152 48 loX1152 :=
  checked (by decide +kernel)

def loXi3 : ℕ :=
  (splice (2*2^30) 96 (splice (2*2^30) 48 loX960 loX1008) (splice (2*2^30) 48 loX1056 (splice (2*2^30) 48 loX1104 loX1152)))

theorem loXi3_ok : Chunk (2^30) (xiEntry (-48)) 960 240 loXi3 :=
  (Chunk.join (n := 96) (m := 144) (s := 960) (by decide) (Chunk.join (n := 48) (m := 48) (s := 960) (by decide) loX960_ok loX1008_ok) (Chunk.join (n := 48) (m := 96) (s := 1056) (by decide) loX1056_ok (Chunk.join (n := 48) (m := 48) (s := 1104) (by decide) loX1104_ok loX1152_ok)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.loXi3_ok
#print axioms Cubic.loXi3_ok
