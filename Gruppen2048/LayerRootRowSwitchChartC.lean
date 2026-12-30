module

public import Gruppen2048.LayerRootRowSwitchSpace
public import Gruppen2048.LayerRoot3431B12Setup
public import Gruppen2048.LayerRoot3431B13Setup
public import Gruppen2048.LayerRoot3431B14Setup

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

open Third Third.Pairing Third.Wide.Three Orb Switch

namespace E12

def basis : Root.Wire := ⟨[111,2,8,64],[[0,80,0,112],[48,0,4,16],[0,1,0,32]]⟩

theorem valid : basis.lower 3 4 7 B12.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 7 := basis.dat B12.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B12.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 7 :=
  (solve_finrank_dim places_good3 B12.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B12.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,1,1,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0,0],[[0,1,0,0,0,0,1],[0,0,0,0,1,0,1],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1,0],[[0,0,0,0,1,1,1],[0,0,0,0,0,1,0],[0,0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,1],[[0,1,0,0,0,0,1],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[1,0,0,0,1,1,0],[1,0,0,0,0,1,0],[0,0,0,0,1,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[1,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,0,0,0,1,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[1,0,1,0,0,0,0],[0,0,0,0,0,0,0],[0,0,1,0,1,1,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [2146304,4194304,8390144,16777216,33564738,68948080,134217794,266417,262177,82560,6272,851973]

theorem packed : columns 7 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 7 1 B12.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 12 :=
  Root.rank B12.ctx.masks hA B12.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 7).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B12.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E12

namespace E13

def basis : Root.Wire := ⟨[54,1,4,32],[[0,40,0,16],[48,0,2,8],[0,40,0,16]]⟩

theorem valid : basis.lower 3 4 6 B13.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B13.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B13.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B13.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B13.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,1,1,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[1,0,0,1,0,0],[0,0,0,1,1,1],[1,0,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[0,0,0,1,1,1],[0,0,0,0,1,0],[0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[1,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,1,0,0],[0,1,0,0,1,0],[0,0,0,1,0,0]]⟩,[[0,1,0,0],[1,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,1,0,0,1,0],[0,0,0,0,0,0],[0,1,0,0,1,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,1],[1,0,1,0]]⟩]
def words : List ℕ := [262144,524672,1048576,2137609,4424760,8426505,33928,512,73746]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B13.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B13.ctx.masks hA B13.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B13.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E13

namespace E14

def basis : Root.Wire := ⟨[1,2,8,128],[[0,160,4,16],[144,0,96,32],[13,162,0,64]]⟩

theorem valid : basis.lower 3 4 8 B14.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 8 := basis.dat B14.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B14.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 8 :=
  (solve_finrank_dim places_good3 B14.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B14.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0,0,0],[[0,0,1,1,0,0,0,0],[0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0,0,0],[[0,0,0,0,1,1,0,1],[1,0,1,0,1,0,0,0],[0,0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1,0,0],[[0,1,0,0,0,1,0,0],[0,0,1,1,1,1,0,1],[0,1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,1,0],[[0,0,0,0,0,0,0,0],[0,0,0,1,0,0,1,0],[0,0,0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,1],[[0,1,0,0,0,1,0,0],[1,0,1,0,1,0,0,0],[0,1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,0,1,0,0],[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0]]⟩,[[0,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,1,1,0],[0,0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0,0],[[0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,1,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [16842752,33685504,67174412,134283264,1049664,268441008,537050146,1088440320,2147620130,5152,262148,1048592,2113536,24576,5243904]

theorem packed : columns 8 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 8 1 B14.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 15 :=
  Root.rank B14.ctx.masks hA B14.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 8).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B14.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E14

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
