module

public import Ruler170.TapFive

/-! Retardos del vértice inferior desde 1200. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def loX1200 : ℕ := 0x7e4d3004fc9784a9f929536bf2473ce7e477a96fc8c1b9df912850bf219a7b7e41c8e8fc80ba35f8fbc63bf1ec3237e3c1b40fc756105f8e51823f1bedeb7e3671eefc6a10a1f8ce7bf3f191afa7e30cd3afc5ec9a1f8b7f2d3f164a757e2b2d72fc538c9df8a17dfbf137c827e2592e2fc485a2df88b1e9bf10b1487e1ffdd6fc3d32f1f874d5ebf0de8ee

theorem loX1200_ok : Chunk (2^30) (xiEntry (-48)) 1200 36 loX1200 :=
  checked (by decide +kernel)

def loX1236 : ℕ := 0x7e83ef78fd04b4f1fa031423f3f97957e7d98dafcf80435f9e9ababf3c69a67e773b3efceb4585f9d0275bf39383e7e70d6b4fcde78f9f9b68763f3603627e6a6b44fcd19eb1f99ccbf3f32cecb7e64257afcc569b9f9851193f2fea097e5e63eafcb9e7d9f96e106bf2d0a397e58a4f8fcae6b59f9571a3bf2a2bd17e52e8e8fca2f4c1f9403033f274ef7

theorem loX1236_ok : Chunk (2^30) (xiEntry (-48)) 1236 36 loX1236 :=
  checked (by decide +kernel)

def loX1272 : ℕ := 0x7ebbb862fd74676dfae2ba43f5b947a7eb5a2e2fd6838b1faca555bf5886f07eaf85f2fd5bfb1dfab1d2dbf5575b37ea961a2fd4faed1fa9932e3f5260ca7ea335fcfd4353ddfa8075bbf4f483c7e9d030efd36ea61fa679b83f4c2c0d7e96c8e4fd2a7271fa4ea473f490c467e90878afd1dec29fa3590bbf45e8eb7e8a3f0cfd1157a1fa1c6093f42c203

theorem loX1272_ok : Chunk (2^30) (xiEntry (-48)) 1272 36 loX1272 :=
  checked (by decide +kernel)

def loX1308 : ℕ := 0x7ef123fefddf612dfbb8f2c3f7664267eeb536cfdd3bc1dfba1a0cbf7378ec7ee57b02fdc80761fb8a2f8bf7089cb7edf9acefdbc4315fb729f33f6d96c87ed9b2dafdb06f51fb5aefebf6a9fe97ed3c330fda48c25fb4321ebf67a5347ecdcbdcfd9899adfb2b3563f64a6af7ec7ccecfd8c9801fb132a73f61a4607ec1c66afd808739fafb015bf5e9e4c

theorem loX1308_ok : Chunk (2^30) (xiEntry (-48)) 1308 36 loX1308 :=
  checked (by decide +kernel)

def loX1344 : ℕ := 0x7f241144fe456009fc8538fbf8ff5fb7f1e892afe3a4bb5fc6f0823f8d2ed97f18f8dafe2f26fdfc58b67bf8a639f7f13605afe23f1edfc42443bf8794527f0dbfbafe18ac9dfc2bb183f84c0f87f081700fe0d5721fc14fe7bf81e9967f02663afe01f18dfbfe2b53f7f0e317efcad70fdf67bfdfbe73833f7c2ece7ef6ecaefdeaf67dfbd0254bf794b73

theorem loX1344_ok : Chunk (2^30) (xiEntry (-48)) 1344 36 loX1344 :=
  checked (by decide +kernel)

def loX1380 : ℕ := 0x7f546232fea627c5fd471423fa83ad37f4f25bcfe9baa91fd32112bfa599637f49e0b8fe911c45fd1cec13fa2f3af7f449332fe867cf9fd07a503fa049be7f3f3d30fe7bccbdfcf23c13f9d9b927f39debefe710ba1fcdcb17bf9ae9327f3477e4fe6639bdfcc7054bf9832a17f2f08aafe5b571dfcb137bbf9577e47f29911efe5063ddfc9b48ebf92b901

theorem loX1380_ok : Chunk (2^30) (xiEntry (-48)) 1380 36 loX1380 :=
  checked (by decide +kernel)

def loXi4 : ℕ :=
  (splice (2*2^30) 108 (splice (2*2^30) 36 loX1200 (splice (2*2^30) 36 loX1236 loX1272)) (splice (2*2^30) 36 loX1308 (splice (2*2^30) 36 loX1344 loX1380)))

theorem loXi4_ok : Chunk (2^30) (xiEntry (-48)) 1200 216 loXi4 :=
  (Chunk.join (n := 108) (m := 108) (s := 1200) (by decide) (Chunk.join (n := 36) (m := 72) (s := 1200) (by decide) loX1200_ok (Chunk.join (n := 36) (m := 36) (s := 1236) (by decide) loX1236_ok loX1272_ok)) (Chunk.join (n := 36) (m := 72) (s := 1308) (by decide) loX1308_ok (Chunk.join (n := 36) (m := 36) (s := 1344) (by decide) loX1344_ok loX1380_ok)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.loXi4_ok
#print axioms Cubic.loXi4_ok
