module

public import Gruppen2048.LayerRootRowSwitchSpace
public import Gruppen2048.LayerRoot3431B6Setup
public import Gruppen2048.LayerRoot3431B7Setup
public import Gruppen2048.LayerRoot3431B8Setup
public import Gruppen2048.LayerRoot3431B9Setup
public import Gruppen2048.LayerRoot3431B10Setup

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

open Third Third.Pairing Third.Wide.Three Orb Switch

namespace E6

def basis : Root.Wire := ⟨[25,2,4,32],[[0,40,56,40],[8,0,60,8],[17,1,0,16]]⟩

theorem valid : basis.lower 3 4 6 B6.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B6.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B6.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B6.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B6.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,1,1,0,0,1],[0,0,1,1,0,1],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[1,0,1,0,1,0],[0,0,1,0,0,0],[0,0,0,0,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,1,0,0,1],[0,0,1,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[1,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,1,0,0]]⟩,[[0,0,1,0],[0,0,1,0],[1,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,1,1,0],[0,0,0,1,1,0],[0,0,0,0,0,0]]⟩,[[0,1,0,1],[1,0,0,1],[0,0,0,0],[1,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[1,0,0,0,1,0],[0,0,0,0,0,0],[0,0,0,1,1,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [274432,524288,1048832,2100006,4391189,8388902,37969,1560,98321]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B6.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B6.ctx.masks hA B6.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B6.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E6

namespace E7

def basis : Root.Wire := ⟨[1,2,4,32],[[0,40,48,24],[56,0,48,8],[56,40,0,16]]⟩

theorem valid : basis.lower 3 4 6 B7.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B7.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B7.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B7.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B7.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,1,0,0,1,1],[1,0,0,1,1,1],[1,1,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[0,0,1,1,0,1],[1,0,1,0,1,0],[1,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,1,1,1,0],[1,0,1,0,1,0],[1,1,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,1,1,0],[0,0,0,0,1,0],[0,0,0,1,0,0]]⟩,[[0,1,1,0],[1,0,1,0],[1,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0]]⟩,[[0,1,0,1],[1,0,0,1],[0,0,0,0],[1,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,1,0],[0,0,0,0,0,0],[0,0,0,0,1,0]]⟩,[[0,0,1,1],[0,0,0,0],[1,0,0,1],[1,0,1,0]]⟩]
def words : List ℕ := [262144,524288,1048576,2145906,4429164,8435038,33816,520,65552]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B7.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B7.ctx.masks hA B7.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B7.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E7

namespace E8

def basis : Root.Wire := ⟨[78,1,4,64],[[0,80,50,8],[72,0,2,16],[120,81,0,32]]⟩

theorem valid : basis.lower 3 4 7 B8.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 7 := basis.dat B8.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B8.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 7 :=
  (solve_finrank_dim places_good3 B8.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B8.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0,0],[[0,1,1,0,0,0,0],[0,1,1,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0,0],[[0,0,0,1,1,1,1],[0,0,0,1,0,0,0],[0,0,0,1,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0,0],[[1,1,1,0,1,1,0],[0,0,0,1,1,0,1],[1,0,0,1,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1,0],[[0,1,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,1],[[1,0,0,0,1,1,0],[0,0,0,1,0,0,0],[1,0,0,1,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,1,0,1,0,0,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,1,0,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,1,1,0],[0,1,0,1,0,1,0],[0,1,0,1,1,0,0]]⟩,[[0,1,0,0],[1,0,1,0],[0,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,1,0,1,0,1,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [2113536,4195078,8388608,16909432,33713207,68947974,134366257,163872,4138,431408,6144,692224]

theorem packed : columns 7 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 7 1 B8.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 12 :=
  Root.rank B8.ctx.masks hA B8.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 7).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B8.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E8

namespace E9

def basis : Root.Wire := ⟨[51,2,4,32],[[0,40,4,56],[24,0,4,8],[0,1,0,16]]⟩

theorem valid : basis.lower 3 4 6 B9.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 6 := basis.dat B9.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B9.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 6 :=
  (solve_finrank_dim places_good3 B9.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B9.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0],[[0,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0],[[0,1,0,0,0,1],[0,0,0,1,0,1],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0],[[0,0,0,1,1,1],[0,0,0,0,1,0],[0,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1],[[0,1,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[1,0,0,1,1,0],[1,0,0,0,1,0],[0,0,0,1,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[1,0,0,0,1,0],[0,0,0,0,0,0],[0,0,0,1,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0],[[0,0,0,0,0,0],[1,0,0,1,1,0],[0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩]
def words : List ℕ := [274432,524288,1048836,2099746,4424760,8388642,33881,32785,1600]

theorem packed : columns 6 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 6 1 B9.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 9 :=
  Root.rank B9.ctx.masks hA B9.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 6).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B9.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E9

namespace E10

def basis : Root.Wire := ⟨[1,2,8,64],[[0,96,4,16],[80,0,4,32],[13,110,0,32]]⟩

theorem valid : basis.lower 3 4 7 B10.cs = true := by decide +kernel

noncomputable def A : Datum 3 4 7 := basis.dat B10.cr valid

theorem hA : basis.Fits A.S A.B := basis.dat_fits B10.cr valid

theorem dim : Module.finrank F (solveSpace A.s) = 7 :=
  (solve_finrank_dim places_good3 B10.eqRows).trans (by decide +kernel)

noncomputable def tensors : Next A 1 ≃ {m : Tensor B10.S // m.good} := allTensors A dim

def generators : List Root.Cap := [⟨⟨[1,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,1,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,1,0,0,0,0],[[0,0,1,1,0,0,0],[0,0,1,1,0,0,0],[1,1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,1,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,1,0,0],[[0,0,0,0,1,1,1],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,1,0],[[0,1,0,0,0,1,0],[0,0,0,0,1,1,1],[0,1,0,0,1,1,1]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,1],[[0,1,0,0,0,1,0],[1,0,0,0,1,0,0],[0,1,0,0,1,0,0]]⟩,[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,1,0,0]]⟩,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,1,0,0],[0,0,0,0,0,0,0],[0,0,0,0,1,0,0]]⟩,[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,1,0,0,0,0]]⟩,[[0,0,1,0],[0,0,1,0],[1,1,0,0],[0,0,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0]]⟩,[[0,0,0,0],[0,0,0,1],[0,0,0,0],[0,1,0,0]]⟩,⟨⟨[0,0,0,0,0,0,0],[[0,0,1,0,0,0,0],[0,0,0,0,0,0,0],[0,0,1,0,1,1,0]]⟩,[[0,0,1,0],[0,0,0,0],[1,0,0,1],[0,0,1,0]]⟩]
def words : List ℕ := [2113536,4227072,8439308,16826368,33818864,68991010,134514850,264224,262160,66052,4096,851972]

theorem packed : columns 7 generators = words := by decide +kernel

theorem verified : (generators.all fun v => v.ok 3 4 7 1 B10.cs basis) = true :=
  by decide +kernel

theorem bound : Module.finrank F (allowed A) ≤ 12 :=
  Root.rank B10.ctx.masks hA B10.ctx.quad (by decide +kernel)

theorem covered : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays 7).length words) ∧ Function.Injective (code A) := by
  rw [← packed]
  exact complete B10.cr hA verified (bound.trans (by decide +kernel))

#print axioms tensors
#print axioms covered

end E10

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
