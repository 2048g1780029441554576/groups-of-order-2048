module

public import Gruppen2048.LayerRootRowSwitchSpace
public import Gruppen2048.LayerRoot3431B1Setup
public import Gruppen2048.LayerRoot3431B2Setup
public import Gruppen2048.LayerRoot3431B3Setup
public import Gruppen2048.LayerRoot3431B4Setup
public import Gruppen2048.LayerRoot3431B5Setup

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

open Third Third.Pairing Third.Wide.Three Orb Switch

namespace E1

def basis : Root.Wire := ⟨[8,7,2,32],[[0,40,53,4],[36,0,1,8],[60,0,0,16]]⟩

theorem valid : basis.lower 3 4 6 B1.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B1.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B1.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B1.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B1.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[1,1,0,0,0,0],[1,1,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,1,0,0],[[1,1,1,0,0,1],[0,0,0,1,0,1],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,1],[[0,0,1,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,1,0],[0,0,0,0,0,0],[1,0,1,0,0,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,1,1,0,1,1],[0,0,0,1,0,0],[0,0,0,1,0,0]]⟩,[[0,1,0,0],[1,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,1,0],[1,0,1,0,1,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [262339,524288,3148327,4424707,9437220,20496,1029,1081910,87040]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B1.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B1.ctx.masks hA B1.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B1.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E1

namespace E2

def basis : Root.Wire := ⟨[1,30,4,32],[[0,48,18,8],[40,0,2,16],[17,40,0,16]]⟩

theorem valid : basis.lower 3 4 6 B2.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B2.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B2.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B2.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B2.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,1,1,0,0,0],[0,1,1,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,1],[[0,0,0,1,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[0,1,1,0,1,0],[0,0,0,1,1,1],[1,0,0,1,1,1]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,0,0,0,0,1],[1,0,0,0,0,0],[0,0,0,1,0,0]]⟩,[[0,1,0,1],[1,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,1,0,0,1,0],[0,1,0,1,0,0],[0,1,0,1,0,0]]⟩,[[0,1,0,0],[1,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,1,0,0,1,0],[0,0,0,1,1,0],[0,0,0,0,0,0]]⟩,[[0,1,0,0],[1,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,1,1,0],[[0,0,1,1,1,1],[1,0,0,1,1,1],[1,1,0,0,0,1]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [266240,524678,1048576,10485800,4431382,2130016,41618,1554,6438524]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B2.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B2.ctx.masks hA B2.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B2.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E2

namespace E3

def basis : Root.Wire := ⟨[1,2,8,32],[[0,48,4,48],[16,0,4,16],[46,62,0,16]]⟩

theorem valid : basis.lower 3 4 6 B3.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B3.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B3.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B3.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B3.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,1,1,0,0],[0,0,1,1,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[0,1,0,0,0,1],[1,0,0,0,1,1],[0,1,0,0,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,0,0,0,1],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,1,0,0,0],[0,0,1,0,0,0],[0,0,1,0,0,0]]⟩,[[0,0,1,0],[0,0,1,0],[1,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,0]]⟩,[[0,1,0,1],[1,0,0,1],[0,0,0,0],[1,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,1,0,0,0],[0,0,0,0,0,0],[0,0,1,0,1,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [262144,536576,1061644,2109440,4402274,8400930,16644,1040,81924]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B3.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B3.ctx.masks hA B3.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B3.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E3

namespace E4

def basis : Root.Wire := ⟨[1,2,8,32],[[0,48,20,16],[48,0,4,16],[45,62,0,16]]⟩

theorem valid : basis.lower 3 4 6 B4.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B4.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B4.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B4.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B4.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,1,1,0,0],[0,0,1,1,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,0,0,0,0],[1,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,1],[[0,0,1,1,1,1],[0,0,0,0,1,1],[1,0,0,0,1,1]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,1],[[0,0,0,1,1,1],[0,0,1,0,1,1],[1,0,1,0,1,1]]⟩,[[0,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,1,0,1,0],[1,0,0,0,1,0],[1,1,0,0,0,0]]⟩,[[0,0,0,1],[0,0,0,1],[0,0,0,0],[1,1,0,0]]⟩,⟨⟨[0,0,0,0,1,1],[[0,0,0,1,1,1],[0,0,0,0,1,1],[1,0,1,0,0,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [266240,532480,1061644,2109440,8400962,12786748,12803384,8402006,12737592]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B4.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B4.ctx.masks hA B4.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B4.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E4

namespace E5

def basis : Root.Wire := ⟨[65,1,4,64],[[0,80,58,8],[72,0,2,16],[39,95,0,32]]⟩

theorem valid : basis.lower 3 4 7 B5.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 7 := basis.dat B5.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B5.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 7 :=
  (solve_finrank_dim places_good3 B5.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B5.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0,0],[[0,1,1,0,0,0,0],[0,1,1,0,0,0,0],[1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,1,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,1,0,0],[[1,1,0,1,0,0,1],[0,0,0,0,1,0,1],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1,0],[[0,0,1,0,0,1,0],[0,0,0,0,0,0,0],[0,0,0,1,0,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0,1],[[1,0,1,1,0,0,1],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,1,0,1,0,0,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,1,0,1,0],[0,0,0,0,0,0,0],[0,0,0,1,1,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,0,0,1,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0]]⟩,[[0,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,0,0,1,0],[0,0,0,0,0,0,0],[0,1,0,0,1,1,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [2113536,4211462,8404992,397346,50341963,68812836,150995021,1042,163872,393256,131362,2082,819234]

theorem packed : columns 7 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 7 1 B5.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 13 :=
  Root.rank B5.ctx.masks hA B5.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 7).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B5.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E5

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
