module

public import Ruler170.TapFive

/-! Retardos del vértice superior desde 1200. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def hiX1200 : ℕ := 0x7e706824fcde4df1f9b797ebf3652957e6b6488fcd44835f9a38f6bf33d1e87e6663f8fcca48a9f98f939bf3152d87e6166b0fcc04fd5f97ba57bf2ed5867e5c6cf6fcb65e39f967c603f2c5a117e577706fcac7455f953f643f29e09c7e528524fca292adf940373bf2769477e4d9794fc98b9c9f92c8a03f24f4337e48ae98fc8eea31f918ef9bf228182

theorem hiX1200_ok : Chunk (2^30) (xiEntry 71) 1200 36 hiX1200 :=
  checked (by decide +kernel)

def hiX1236 : ℕ := 0x7ea25930fd41ba05fa7d8183f4ef1a37e9c65b6fd35cf65fa65a4ebf4bf5257e966ae8fd29d621fa4dab0bf48f5007e9068cafd1dce45fa35940bf45f1397e8a5f6cfd11b7e5fa1d601bf42ef3e7e84900efd069919fa0824a3f4062f17e7f82befcfc7f75f9f3f363f3ddd0c7e7a777efcf26a11f9dfcadbf3b58467e756e8cfce85965f9cbac0bf38d4bf

theorem hiX1236_ok : Chunk (2^30) (xiEntry 71) 1236 36 hiX1236 :=
  checked (by decide +kernel)

def hiX1272 : ℕ := 0x7ed69894fdaa5aa9fb4f0663f692ab17ed0e8b2fd9ef70dfb38378bf664fe17ecb312afd93842dfb214a2bf6371427ec57204fd880219fb0a3e6bf608ed87ebfab4cfd7c70e1faf3146bf5da8a67eb9dd08fd70d095fadbcc53f5abeb37eb40740fd652145fac4663bf57d1017eae29fefd596309faace24bf54df957ea8454cfd4d95edfa9540abf51ea74

theorem hiX1272_ok : Chunk (2^30) (xiEntry 71) 1272 36 hiX1272 :=
  checked (by decide +kernel)

def hiX1308 : ℕ := 0x7f086a36fe0e2119fc16d98bf822ddc7f030090fe0349d5fc012313f7f76107efd8efefdf862b9fbeb4cfbf7cba507ef81586fded6bd9fbd5575bf79faa17ef29430fde26541fbbf4253f7737057eed0b02fdd74f01fba90dfbf746f817ee77a08fdcc2925fb92ba83f71a4197ee1e148fdc0f3c5fb7c4803f6ed4d17edc40c8fdb5aee9fb65b693f6c01ad

theorem hiX1308_ok : Chunk (2^30) (xiEntry 71) 1308 36 hiX1308 :=
  checked (by decide +kernel)

def hiX1344 : ℕ := 0x7f37b7b8fe6ce071fcd4a0dbf99efd87f3296a8fe629a3dfcc00c43f975c407f2d6d6efe5843b1fcab570bf94c4947f283c0cfe4ddce1fc968143f9228d87f23028efe4365d5fc818b13f8f890f7f1dc0f6fe38de9dfc6c7493f8ce53d7f18774efe2e4745fc573ddbf8a3d657f13259cfe239fddfc41e70bf87918a7f0dcbe8fe18e875fc2c703bf84e1b1

theorem hiX1344_ok : Chunk (2^30) (xiEntry 71) 1344 36 hiX1344 :=
  checked (by decide +kernel)

def hiX1380 : ℕ := 0x7f646daefec671b1fd880dfbfb066ce7f5f9734febcc08dfd74a353fadf86d7f5ab85cfeb2feadfd611733fab85de7f55d128fea92c19fd4d69bbfa90f247f50e19efe9f48e1fd399af3fa694417f4be9c6fe955509fd25aaf3fa415397f46e9a2fe8b509dfd1199e3fa1920e7f41e13cfe813bb1fcfd67c3f9f0ac27f3cd096fe771649fce914bbf9c7f5a

theorem hiX1380_ok : Chunk (2^30) (xiEntry 71) 1380 36 hiX1380 :=
  checked (by decide +kernel)

def hiXi4 : ℕ :=
  (splice (2*2^30) 108 (splice (2*2^30) 36 hiX1200 (splice (2*2^30) 36 hiX1236 hiX1272)) (splice (2*2^30) 36 hiX1308 (splice (2*2^30) 36 hiX1344 hiX1380)))

theorem hiXi4_ok : Chunk (2^30) (xiEntry 71) 1200 216 hiXi4 :=
  (Chunk.join (n := 108) (m := 108) (s := 1200) (by decide) (Chunk.join (n := 36) (m := 72) (s := 1200) (by decide) hiX1200_ok (Chunk.join (n := 36) (m := 36) (s := 1236) (by decide) hiX1236_ok hiX1272_ok)) (Chunk.join (n := 36) (m := 72) (s := 1308) (by decide) hiX1308_ok (Chunk.join (n := 36) (m := 36) (s := 1344) (by decide) hiX1344_ok hiX1380_ok)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hiXi4_ok
#print axioms Cubic.hiXi4_ok
