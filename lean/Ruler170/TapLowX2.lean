module

public import Ruler170.TapFive

/-! Retardos del vértice inferior desde 480. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def loX480 : ℕ := 0x7fe0feaaffc9f8b9ffa3f383ff6801a7ff10658ffea1e95ffe46c33ffe94cd80013af5000a9e3200259824006bfe080119c41002b77120067765c00f013580222a01004ca8b600aa05dc01758aa8032e3f1006e329a00ed459401fc61d8043c9cb0090142e01313464028496a8054db4900b24cde0175d134030e26d8066181d00d4dc1e01bb1ac403990ff80777ffd00f7c14a02010fdc04254f980891297011afbc20247af4404b2e31809acf99013e8ade028ef7940541c7d

theorem loX480_ok : Chunk (2^30) (xiEntry (-48)) 480 48 loX480 :=
  checked (by decide +kernel)

def loX528 : ℕ := 0x7f2e9c4efe641e91fcd614d3f9c7f087f3c79defe7ff135fd0de923fa37f727f4a866efe9c21d1fd46793bfaa97527f58c1e4feb8b025fd7fc4abfb1c6977f672c1cfed59bedfdb9cae3fb90d317f75c4f6fef2e4e1fdf48b4bfc06b0d7f848c48ff108ab5fe30054bfc7e0167f9381ecff2e8d19fe6c383bfcf6c397fa2a5b6ff4cebb1fea9236bfd70f5d7fb1f778ff6ba625fee6c623fdec96d7fc17704ff8abc11ff251f9bfe69a4d7fd12426ffaa2d11ff642f03fee81e6

theorem loX528_ok : Chunk (2^30) (xiEntry (-48)) 528 48 loX528 :=
  checked (by decide +kernel)

def loX576 : ℕ := 0x7e96ab56fd331f75fa71dc63f4fb0ba7ea24ecafd4a7e3dfaa0c9b3f55945b7eae21fcfd623c79fad075e3f5b8fd87eba24e4fd7a5a25fb00e0f3f61a3317ec65780fd92d739fb320ac3f67ce607ed2b9cafdabb39dfb63f333f6e11627edf4bb4fdc4ef41fb969a13f746c307eec0d36fdde8a09fbc9ff2bf7adec57ef8fe40fdf883ddfbfe224bf8169177f061ec2fe12dc95fc33032bf880b1f7f136ea8fe2d9411fc68a173f8ec4d27f20ede0fe48aa1dfc9efccbf959623

theorem loX576_ok : Chunk (2^30) (xiEntry (-48)) 576 48 loX576 :=
  checked (by decide +kernel)

def loX624 : ℕ := 0x7e198650fc37b81df878d303f1048327e22eefcfc4aa111f89ed423f150e3f7e2c86e8fc5de891f8c59273f19ebf47e364e28fc718ec1f8ed0e43f1ee15b7e4044d2fc8593d1f91547d3f23ee7c7e4a6af6fc99f7d9f93e3f6bf2913617e54c0a2fcaebafdf967f54bf2e500f7e5f45e6fcc3dd51f9926993f33a48e7e69faccfcd95ef1f9bd9c7bf3910e07e74df5efcef3fedf9e98e23f3e950c7e7ff3a2fd058051fa163ea3f4431137e8b379efd1c2025fa43ae0bf49e4f7

theorem loX624_ok : Chunk (2^30) (xiEntry (-48)) 624 48 loX624 :=
  checked (by decide +kernel)

def loX672 : ℕ := 0x7db6dc52fb714d65f6e9cfb3ede22007dbe16f0fb7fd975f707158bee1d0737dc57f48fb8ec111f725129bee595d27dcd1582fb9e0485f743c78bee972327dd4d9cafbada425f76334fbeed65a77ddccc42fbbda039f7835b73ef170427de4ed12fbcdf911f7a43b9bef592167ded3c5cfbdeaeedf7c5d5ebef9cb347df5ba42fbefc211f7e82ae3efe1bac7dfe66e2fc0132b9f80b3b13f02838d7e07425efc130125f82f06dbf0702e57e104cd0fc252d8df8538eb3f0b99c3

theorem loX672_ok : Chunk (2^30) (xiEntry (-48)) 672 48 loX672 :=
  checked (by decide +kernel)

def loX720 : ℕ := 0x7d6dc824fade1a91f5c1547beb8cfd37d72ece4fae879adf5d63dfbebb726f7d783cf6faf32f8df5ebd53bebe2aca7d7db894fafe3ca1f6021b2bec0f9017d835ff8fb09a161f619109bec3dd307d89335cfb155e39f630b683ec6d7747d8f32f6fb217399f6490da3ec9e7e77d955efcfb2de1e9f66216dbecd0ea37d9bb7a0fb3aa991f67bd2fbed04bc27da23d18fb47caf9f69642cbed39f5d7da8ef92fb554681f6b16703ed7098b7dafcf42fb631c85f6cd406beda8a65

theorem loX720_ok : Chunk (2^30) (xiEntry (-48)) 720 48 loX720 :=
  checked (by decide +kernel)

def loX768 : ℕ := 0x7d3ce7dafa7b607df4f9ec93e9fa4447d401870fa81d5b5f506ff23ea14b9e7d437138fa889b75f514b313ea3072d7d46f27afa8fb24df523097bea4d7137d4a9c7efa971ac9f532037bea6bb757d4e6f8afa9ed57df541a22bea8b4757d526be4faa6e2f1f551e69beaac2377d5691d2faaf43adf562d1dbeace4db7d5ae198fab7f835f57464fbeaf1c847d5f5b74fac10111f586a103eb169517d63ffacfaca5ebdf59986f3eb3cb637d68ce7cfad411c1f5ad17cbeb642d9

theorem loX768_ok : Chunk (2^30) (xiEntry (-48)) 768 48 loX768 :=
  checked (by decide +kernel)

def loX816 : ℕ := 0x7d22736afa4592e5f48c8703e91be297d23d92cfa48709df49266ebe927eb77d256370fa4b9781f498d973e9351a57d271288fa4f0835f49fdffbe94371c7d28e6c8fa52c361f4a77bc3e952f457d2ae080fa56c9a5f4afae0be963a497d2d0002fa5b1ba5f4b8781be97584f7d2f459cfa5fba01f4c1db33e9889807d31b1a0fa64a555f4cbd88be99ce037d34445afa69de41f4d6715be9b25ff7d36fe1afa6f6559f4e1a6d3e9c919a7d39df2cfa753b3df4ed7a2be9e10fa

theorem loX816_ok : Chunk (2^30) (xiEntry (-48)) 816 48 loX816 :=
  checked (by decide +kernel)

def loX864 : ℕ := 0x7d1c53c0fa388679f470d2e3e8e141d7d1c1dc0fa382a99f4703b83e8e053f7d1c0828fa380fb9f4702683e8e06b87d1c1352fa38368df470953be8e18b47d1c3f9afa389fc9f471891be8e3b617d1c8d5afa394c1df4730383e8e6eea7d1cfce8fa3a3c3df47505e3e8eb37b7d1d8e9cfa3b70d5f477918be8f09427d1e42d2fa3cea9df47aa7e3e8f70697d1f19defa3eaa39f47e4a43e8fe91c7d201418fa40b061f4827a03e9073867d2131d4fa42fdb5f487387be910fd2

theorem loX864_ok : Chunk (2^30) (xiEntry (-48)) 864 48 loX864 :=
  checked (by decide +kernel)

def loX912 : ℕ := 0x7d2838d2fa4f9d09f49d97d3e937f907d269a0cfa4c6d75f49754abe92baae7d251756fa497629f4918273e9203f67d23b108fa46b7e5f48c22a3e915b987d226786fa443361f48736bbe90c1c17d213b2cfa41e961f482c033e9036a27d202c58fa3fda99f47ec07be8fba697d1f3b68fa3e07c5f47b390be8f4d457d1e68b8fa3c71a5f4782b5be8eef647d1db4a6fa3b18edf47598dbe8ea0f47d1d1f90fa39fe59f47382fbe8e62257d1ca9cefa39229df471eb33e8e3323

theorem loX912_ok : Chunk (2^30) (xiEntry (-48)) 912 48 loX912 :=
  checked (by decide +kernel)

def loXi2 : ℕ :=
  (splice (2*2^30) 240 (splice (2*2^30) 96 (splice (2*2^30) 48 loX480 loX528) (splice (2*2^30) 48 loX576 (splice (2*2^30) 48 loX624 loX672))) (splice (2*2^30) 96 (splice (2*2^30) 48 loX720 loX768) (splice (2*2^30) 48 loX816 (splice (2*2^30) 48 loX864 loX912))))

theorem loXi2_ok : Chunk (2^30) (xiEntry (-48)) 480 480 loXi2 :=
  (Chunk.join (n := 240) (m := 240) (s := 480) (by decide) (Chunk.join (n := 96) (m := 144) (s := 480) (by decide) (Chunk.join (n := 48) (m := 48) (s := 480) (by decide) loX480_ok loX528_ok) (Chunk.join (n := 48) (m := 96) (s := 576) (by decide) loX576_ok (Chunk.join (n := 48) (m := 48) (s := 624) (by decide) loX624_ok loX672_ok))) (Chunk.join (n := 96) (m := 144) (s := 720) (by decide) (Chunk.join (n := 48) (m := 48) (s := 720) (by decide) loX720_ok loX768_ok) (Chunk.join (n := 48) (m := 96) (s := 816) (by decide) loX816_ok (Chunk.join (n := 48) (m := 48) (s := 864) (by decide) loX864_ok loX912_ok))))

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.loXi2_ok
#print axioms Cubic.loXi2_ok
