module

public import Ruler170.TapFive

/-! Retardos del vértice superior desde 480. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def hiX480 : ℕ := 0x7f5c57dcfebf099dfd8ad16bfb2f3407f691b40fed8a535fdbe3233fb9648b7f760838fef293e5fdf2390bfbfea947f831ea6ff0cd571fe26e583fc6854e7f905e6cff2769a1fe5c371bfcd34a77f9dc768ff425029fe922d43fd3f88e7fab5978ff5d88c5fec8c773fdad0f17fb91476ff79132dff00050bfe1bdbc7fc6f83aff94ef09ff37e563fe8bedb7fd5049affb11c0dff7067dbfefd4377fe3396affcd99d5ffa98bbbff6fdba7ff1967cffea680dffe35043ffe3b4c80001ba10007864e001db4ac0058cd5800ec8a50024f4360058b82400cf238801d9d510042b152009459dc0146b5c802c99710060bd3600d098e401bf824803bbcc9007f1772010d745c0239871804b071d009dbf86014aeb4c02b4c26805a783100bcb4f60188fcb40331322806a0fc100dbf74201c7a78c03aed43

theorem hiX480_ok : Chunk (2^30) (xiEntry 71) 480 80 hiX480 :=
  checked (by decide +kernel)

def hiX560 : ℕ := 0x7e7f96c6fd03e1c1fa11367bf43567f7e890f02fd16e755fa376bd3f4822727e92b176fd2a4159fa5e4a1bf4d03837e9c7e28fd3defe1fa85d173f51f9b77ea67524fd51f2fdfaae01fbf5705117eb0966cfd664ab5fad6dbbbf5c25937ebae206fd7af711fb005ecbf615b407ec557f2fd8ff819fb2a8b2bf66a6167ecff836fda54dc5fb5560dbf6c06177edac2cafdbaf819fb80dfd3f717b407ee5b7b0fdd0f70dfbad0803f77058f7ef0d6e0fde74a91fbd9d94bf7ca5017efc2056fdfdf299fc07539bf8259927f079406fe14ef15fc3576c3f88233d7f1331e6fe2c3fe9fc64429bf8e01fc7f1ef9ecfe43e501fc93b6dbf93f5c77f2aec06fe5bde3dfcc3d35bf99fe977f370824fe742b79fcf497c3fa01c627f434e36fe8ccc8dfd2603d3fa64f1f7f4fbe26fea5c155fd58172bfac96c2

theorem hiX560_ok : Chunk (2^30) (xiEntry 71) 560 80 hiX560 :=
  checked (by decide +kernel)

def hiX640 : ℕ := 0x7de46236fbcbdb91f79def73ef486387dea9f88fbd86a45f7b73503ef7b3f27df1050afbe54971f7d11babefaf5d27df792e6fbf2795df7eba403efe4bee7dfe4940fbfffa5df806cea3f01b6567e05283cfc0dccb5f8229c13f05351d7e0c3000fc1bf0a9f83f0ce3f08c8557e1360aefc2a6681f85c219bf0c700e7e1aba64fc392e81f879dabbf102c577e223d44fc4848ddf89838bbf13fd417e29e96cfc57b5d9f8b73c13f17e2d97e31bef6fc6775a9f8d6e52bf1bdd2c7e39be00fc778885f8f73473f1fec497e41e6a2fc87ee99f9182a4bf24103b7e4a38f4fc98a81df939c713f28490d7e52b50cfca9b535f95c0b23f2c96ca7e5b5afefcbb1611f97ef6c3f30f97c7e642ae0fccccad1f9a28a43f35712c7e6d24c2fcded399f9c6c5e3f39fde37e7648b4fcf1308df9eba9e3f3e9fa7

theorem hiX640_ok : Chunk (2^30) (xiEntry 71) 640 80 hiX640 :=
  checked (by decide +kernel)

def hiX720 : ℕ := 0x7d87769cfb108729f6244b2bec4f21f7d8ab7f6fb171bddf63198abec6a0557d8e1d6efb1df8f1f63f7723ec860b17d91a742fb251eddf64de793eca33527d9555b2fb2c8e1df65ceae3ecc18587d9928f8fb344725f66c81fbece0fdf7d9d2150fb3c4a71f67caddbed01a057da13ef4fb449871f68d6f5bed236e67da5821efb4d3199f69ec75bed4669f7da9eb04fb561655f6b0b6c3ed6a94b7dae79defb5f4715f6c33e63ed8ff067db32ee4fb68c445f6d65f23edb67ea7db80a48fb728e4df6ea19bbedde4117dbd0c40fb7ca599f6fe6f13ee073957dc234fefb870a85f7135fe3ee3168e7dc784b4fb91bd7df728ecebee5cd167dccfb92fb9cbed9f73f16fbee897437dd299c6fba80efdf755dec3eeb752d7dd85f80fbb3ae41f76d44fbeee66eb7dde4cecfbbf9d01f7854a53ef16c92

theorem hiX720_ok : Chunk (2^30) (xiEntry 71) 720 80 hiX720 :=
  checked (by decide +kernel)

def hiX800 : ℕ := 0x7d626c06fac525a5f58aee0beb1730d7d63129cfac68211f58dc583eb1d1d37d63d7d8fac81bf5f591182beb240077d64bc04fac9f3ddf594e733eb2bdd17d65bf6efacc0a65f59933cbeb34b557d66e260face6025f59dff13eb3e8ba7d682526fad0f5b1f5a34a3beb496247d698806fad3cb99f5a9166beb553b87d6b0b4efad6e275f5af64c3eb6219a7d6caf46fada3ad1f5b6366beb6ffef7d6e7434faddd53df5bd8c7beb7eeda7d705a60fae1b24df5c56813eb8ee7f7d726212fae5d289f5cdca53eb9ff017d748b90faea367df5d6b443ebb20827d76d71efaeedeb9f5e02703ebc53267d794500faf3cbbdf5ea23a3ebd970e7d7bd57efaf8fe19f5f4ab2bebeec5c7d7e88d6fafe764df5ffbeabec053307d815f4efb0434e1f60b5f23ec1cbad7d845924fb0a3a55f6178da3ec355f2

theorem hiX800_ok : Chunk (2^30) (xiEntry 71) 800 80 hiX800 :=
  checked (by decide +kernel)

def hiX880 : ℕ := 0x7d6cb296fad8a1fdf5afc3a3eb5c92a7d6b3546fad5b37df5a9fef3eb513a27d69d056fad2f5e5f5a49c6beb46a687d688416fad069d9f59f9d53eb3cda77d6750dcface1001f59b02f3eb33d877d6636fafacbe905f596ce93eb2ba327d6536c2fac9f581f5930183eb243d17d645086fac83621f58f9d03eb1da8c7d638498fac6ab85f58ca263eb17e8d7d62d34afac55651f58a12e3eb12ffc7d623cecfac43729f587efc3eb0ef027d61c1d0fac34ea9f5863a53eb0bbc77d616246fac29d79f584f3cbeb096747d611ea0fac22439f5841d73eb07f317d60f72efac1e385f583b883eb076257d60ec3efac1dc01f583c643eb07b787d60fe20fac20e49f58447ebeb08f527d612d24fac27af9f5853eb3eb0b1da7d617998fac322b1f586abd3eb0e3387d61e3cafac4060df588908beb12391

theorem hiX880_ok : Chunk (2^30) (xiEntry 71) 880 80 hiX880 :=
  checked (by decide +kernel)

def hiXi2 : ℕ :=
  (splice (2*2^30) 240 (splice (2*2^30) 80 hiX480 (splice (2*2^30) 80 hiX560 hiX640)) (splice (2*2^30) 80 hiX720 (splice (2*2^30) 80 hiX800 hiX880)))

theorem hiXi2_ok : Chunk (2^30) (xiEntry 71) 480 480 hiXi2 :=
  (Chunk.join (n := 240) (m := 240) (s := 480) (by decide) (Chunk.join (n := 80) (m := 160) (s := 480) (by decide) hiX480_ok (Chunk.join (n := 80) (m := 80) (s := 560) (by decide) hiX560_ok hiX640_ok)) (Chunk.join (n := 80) (m := 160) (s := 720) (by decide) hiX720_ok (Chunk.join (n := 80) (m := 80) (s := 800) (by decide) hiX800_ok hiX880_ok)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hiXi2_ok
#print axioms Cubic.hiXi2_ok
