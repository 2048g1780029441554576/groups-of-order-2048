module
public import Gruppen2048.FlatVMass3
public import Gruppen2048.FlatVMass16
public import Gruppen2048.FlatVMass19
public import Gruppen2048.FlatVMass64
public import Gruppen2048.FlatVMass67
public import Gruppen2048.FlatVMass80
public import Gruppen2048.FlatVMass83

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem weight0 : atIndex (indexAt 0) = 3393 := by
  have h : atlas (indexAt 0) = atlas ⟨0,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass0
theorem weight1 : atIndex (indexAt 1) = 721 := by
  have h : atlas (indexAt 1) = atlas ⟨3,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass3
theorem weight2 : atIndex (indexAt 2) = 3393 := by
  have h : atlas (indexAt 2) = atlas ⟨0,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass0
theorem weight3 : atIndex (indexAt 3) = 721 := by
  have h : atlas (indexAt 3) = atlas ⟨3,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass3
theorem weight4 : atIndex (indexAt 4) = 3393 := by
  have h : atlas (indexAt 4) = atlas ⟨0,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass0
theorem weight5 : atIndex (indexAt 5) = 721 := by
  have h : atlas (indexAt 5) = atlas ⟨3,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass3
theorem weight6 : atIndex (indexAt 6) = 3393 := by
  have h : atlas (indexAt 6) = atlas ⟨0,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass0
theorem weight7 : atIndex (indexAt 7) = 721 := by
  have h : atlas (indexAt 7) = atlas ⟨3,false,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass3
theorem weight8 : atIndex (indexAt 8) = 41 := by
  have h : atlas (indexAt 8) = atlas ⟨0,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass16
theorem weight9 : atIndex (indexAt 9) = 13 := by
  have h : atlas (indexAt 9) = atlas ⟨3,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass19
theorem weight10 : atIndex (indexAt 10) = 41 := by
  have h : atlas (indexAt 10) = atlas ⟨0,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass16
theorem weight11 : atIndex (indexAt 11) = 13 := by
  have h : atlas (indexAt 11) = atlas ⟨3,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass19
theorem weight12 : atIndex (indexAt 12) = 41 := by
  have h : atlas (indexAt 12) = atlas ⟨0,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass16
theorem weight13 : atIndex (indexAt 13) = 13 := by
  have h : atlas (indexAt 13) = atlas ⟨3,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass19
theorem weight14 : atIndex (indexAt 14) = 41 := by
  have h : atlas (indexAt 14) = atlas ⟨0,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass16
theorem weight15 : atIndex (indexAt 15) = 13 := by
  have h : atlas (indexAt 15) = atlas ⟨3,true,false⟩ := by decide +kernel
  rw [atIndex,h]; exact mass19
theorem weight16 : atIndex (indexAt 16) = 1360 := by
  have h : atlas (indexAt 16) = atlas ⟨0,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass64
theorem weight17 : atIndex (indexAt 17) = 222 := by
  have h : atlas (indexAt 17) = atlas ⟨3,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass67
theorem weight18 : atIndex (indexAt 18) = 1360 := by
  have h : atlas (indexAt 18) = atlas ⟨0,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass64
theorem weight19 : atIndex (indexAt 19) = 222 := by
  have h : atlas (indexAt 19) = atlas ⟨3,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass67
theorem weight20 : atIndex (indexAt 20) = 1360 := by
  have h : atlas (indexAt 20) = atlas ⟨0,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass64
theorem weight21 : atIndex (indexAt 21) = 222 := by
  have h : atlas (indexAt 21) = atlas ⟨3,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass67
theorem weight22 : atIndex (indexAt 22) = 1360 := by
  have h : atlas (indexAt 22) = atlas ⟨0,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass64
theorem weight23 : atIndex (indexAt 23) = 222 := by
  have h : atlas (indexAt 23) = atlas ⟨3,false,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass67
theorem weight24 : atIndex (indexAt 24) = 41 := by
  have h : atlas (indexAt 24) = atlas ⟨0,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass80
theorem weight25 : atIndex (indexAt 25) = 13 := by
  have h : atlas (indexAt 25) = atlas ⟨3,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass83
theorem weight26 : atIndex (indexAt 26) = 41 := by
  have h : atlas (indexAt 26) = atlas ⟨0,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass80
theorem weight27 : atIndex (indexAt 27) = 13 := by
  have h : atlas (indexAt 27) = atlas ⟨3,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass83
theorem weight28 : atIndex (indexAt 28) = 41 := by
  have h : atlas (indexAt 28) = atlas ⟨0,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass80
theorem weight29 : atIndex (indexAt 29) = 13 := by
  have h : atlas (indexAt 29) = atlas ⟨3,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass83
theorem weight30 : atIndex (indexAt 30) = 41 := by
  have h : atlas (indexAt 30) = atlas ⟨0,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass80
theorem weight31 : atIndex (indexAt 31) = 13 := by
  have h : atlas (indexAt 31) = atlas ⟨3,true,true⟩ := by decide +kernel
  rw [atIndex,h]; exact mass83

theorem total : Nat.card Catalogue = 23216 := by
  rw [card_catalogue]
  simp only [summ,weight0,weight1,weight2,weight3,weight4,weight5,weight6,weight7,weight8,weight9,weight10,weight11,weight12,weight13,weight14,weight15,weight16,weight17,weight18,weight19,weight20,weight21,weight22,weight23,weight24,weight25,weight26,weight27,weight28,weight29,weight30,weight31]

#print axioms total

end Gruppen2048.Flat.V
