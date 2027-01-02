module

public import Ruler170.TapFive

/-! Lectura simultánea de las dos antidiagonales en el vértice superior. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def upRise1024 : ℕ := 0x84a891d5094df11212957f2c251e3cc84a22ff1094131ae127c092424eb622849bd6cd093483c21262b5fc24b8cd38495865b0927e7321249858424867d9848f3e8f091b5bea12307794245472e8488ff5f090ee1d212178bf42422acc8482c8bd090278d611fec27c23f12ad847c9a9f08f620d611e61af423bfecb847674f908e9d9c211cd953c238ef21847057bd08dda37e11b53114235e3a8846a42e308d17df6119cee5c232dc5b8464365d08c569121184ccdc22fd935845e322308b964ba116ccc7422cda2f8458362508ad70da1154ece4229df448452425908a18d5a113d2e14226e86e844c56b70895ba2611258fc4223f5a7
def upFall1024 : ℕ := 0x81022e0702050d82040b7e6c0819c48810391a70207d5b6041110bc0824ed08104f731020aa1be0416aabc083024d81065ea7020d71a2041c4c6c083b6c28107c80b021045660421f5e40846c2f8109336302131d0e0427a7240852296810aa0af0215f89e042d6044085d9f8810c0ff10218d8220433213c0869257810d812d021bbb9a0438ea2c0874bb4810ef467021ea30a043ebb0c08806108110699f02218e7a044493ec088c16d8111e0d902247df2044a74e40897dcc81135a190227717204505dec08a3b2e8114d55f022a690604564f1c08af995811652b1022d64ae045c487c08bb9038117d20f0230647604624a1408c7978

theorem upRise1024_pair :
    Chunk (2^30) (minusEntry 71) 1024 64 upRise1024 ∧
    Chunk (2^30) (plusEntry 71) 1024 64 upFall1024 := by
  have P : check (2^30) (minusEntry 71) 1024 64 upRise1024 = true ∧
      check (2^30) (plusEntry 71) 1024 64 upFall1024 = true := by decide +kernel
  exact ⟨checked P.1,checked P.2⟩

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.upRise1024_pair
#print axioms Cubic.upRise1024_pair
