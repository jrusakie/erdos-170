module

public import Ruler170.TapFive

/-! Retardos del vértice superior desde 960. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def hiX960 : ℕ := 0x7d8588c2fb09c98df611083bec1d04d7d83006cfb04c309f6070f9bec093c97d808c88faffe599f5fd697bebf619f7d7e2d6efafb31e1f5f4171bebe39f77d7be36efaf6a889f5eb19cbebd1cfd7d79aedefaf24a39f5e272ebebc0adb7d779010faee179df5da23bbebb03b97d75875afaea1155f5d22d8beba07c27d739510fae6380df5ca91b3eb917207d71b982fae28c6df5c3517beb831fc7d6ff508fadf0f1df5bc6e33eb758817d6e47f2fadbc0bdf5b5e923eb68ad8

theorem hiX960_ok : Chunk (2^30) (xiEntry 71) 960 48 hiX960 :=
  checked (by decide +kernel)

def hiX1008 : ℕ := 0x7da9b152fb51ad99f69ff52bed392667da64d52fb4aedc1f69285dbed1e68b7da2f9befb444ee9f68558e3ed043057d9fb6eefb3dd1c5f6786fabecea8027d9c8536fb3776fdf66bcb83ecd15ae7d9964f2fb313f49f65f6ddbecb8c337d965678fb2b2b59f6535813eca0bc07d935a22fb253bddf6478b8bec894807d90704afb1f7189f63c09abec726a17d8d994cfb19cd11f630d3e3ec5c2507d8ad57efb144f29f625eb9bec467b97d882538fb0ef879f61b51fbec31700

theorem hiX1008_ok : Chunk (2^30) (xiEntry 71) 1008 48 hiX1008 :=
  checked (by decide +kernel)

def hiX1056 : ℕ := 0x7dd6e7d4fbabc5ddf7537b33ee9edb77dd2d8d6fba3ae0df74357fbee7eae07dced64cfb9baf4df7336733ee5ee617dcae08afb93ca45f723aa33ee3f8657dc6f7e0fb8bff95f714223bee209157dc31ca2fb844fe9f704d093ee0209a7dbf4f22fb7cbbe5f6f5b693ede3f1d7dbb8fb6fb754431f6e6d58bedc64ca7db7deb2fb6de975f6d82ec3eda91cb7db43c6afb66ac61f6c9c39bed8c6497db0a932fb5f8d95f6bb9563ed702707dad2564fb588dc5f6ada57bed5466c

theorem hiX1056_ok : Chunk (2^30) (xiEntry 71) 1056 48 hiX1056 :=
  checked (by decide +kernel)

def hiX1104 : ℕ := 0x7e0af55efc13a309f822b8cbf03c5b57e06692efc0a8ef9f810996bf0182e27e01e5c0fc018c99f7fe9dabeff448e7dfd6b62fbf89c7df7ecc6cbefd0ade7df8fa62fbefbf41f7db15f3efad5fa7df4930afbe6f581f7c98c5bef8a6077df035aafbde3fd1f7b82b3bef67b2d7debe28efbd59ed5f7a6f3cbef455927de79a04fbcd1325f795e743ef2355f7de35c5efbc49d61f78506e3ef01aba7ddf29e8fbbc3e29f77453ebeee05cd7ddb02f6fbb3f61df763cf9beebf6be

theorem hiX1104_ok : Chunk (2^30) (xiEntry 71) 1104 48 hiX1104 :=
  checked (by decide +kernel)

def hiX1152 : ℕ := 0x7e43ca72fc852465f905691bf2011567e3eeb68fc7b68f5f8f1f78bf1da3d27e3a11befc71b865f8de9c0bf1b39187e353dbafc681345f8cb57abf18d14a7e306fa0fc5e7a1df8b82b8bf166c8d7e2ba7b8fc54ed7df8a518bbf140b037e26e648fc4b6df1f8922053f11acd07e222b9afc41fc09f87f4383f0f52187e1d77f4fc389859f86c836bf0cfaff7e18cb9efc2f4369f859e123f0aa7ab7e1426e2fc25fdd5f8475dd3f08583f7e0f8a08fc1cc82df834faabf060ce0

theorem hiX1152_ok : Chunk (2^30) (xiEntry 71) 1152 48 hiX1152 :=
  checked (by decide +kernel)

def hiXi3 : ℕ :=
  (splice (2*2^30) 96 (splice (2*2^30) 48 hiX960 hiX1008) (splice (2*2^30) 48 hiX1056 (splice (2*2^30) 48 hiX1104 hiX1152)))

theorem hiXi3_ok : Chunk (2^30) (xiEntry 71) 960 240 hiXi3 :=
  (Chunk.join (n := 96) (m := 144) (s := 960) (by decide) (Chunk.join (n := 48) (m := 48) (s := 960) (by decide) hiX960_ok hiX1008_ok) (Chunk.join (n := 48) (m := 96) (s := 1056) (by decide) hiX1056_ok (Chunk.join (n := 48) (m := 48) (s := 1104) (by decide) hiX1104_ok hiX1152_ok)))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.hiXi3_ok
#print axioms Cubic.hiXi3_ok
