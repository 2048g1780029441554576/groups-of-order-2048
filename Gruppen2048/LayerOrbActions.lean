module

public import Gruppen2048.LayerOrbCertB
public import Gruppen2048.LayerOrbFront
public import Gruppen2048.LayerOrbStab
public import Gruppen2048.LayerOrbLift

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Pairing

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Orb

set_option Elab.async false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 500000

open Third.Wide Third.Wide.Diagonal

def orbFactors0 : Diagonal.Factors 2 :=
  ⟨LinearMap.pi ![coordForm 0,coordForm 1],LinearMap.pi ![coordForm 0,coordForm 1]⟩

theorem orbShape0 : Diagonal.Represents F0.s (front 2 3) orbFactors0 :=
  Diagonal.represents places_good5 (rs := [1, 32]) (orbSolveRows 0) (by decide +kernel)

theorem orbTests0 : ∀ k, Samples (r := 2) 228 (members orbTop0).get (Three.qcols k) 3 2 3 3 := by
  decide +kernel

theorem orbFront0 : Front (r := 2) (n := 3) (stab (table 0)) (members orbTop0) := by
  rw [orbParent 0 (by decide)]
  exact front_quad orbShape0 (t := 228) (by decide +kernel) orbTop0_ok.good orbTests0
    (by decide +kernel)


def orbFactors1 : Diagonal.Factors 2 :=
  ⟨LinearMap.pi ![coordForm 0,coordForm 0 + coordForm 1],LinearMap.pi ![coordForm 0,coordForm 1]⟩

theorem orbShape1 : Diagonal.Represents F1.s (front 2 3) orbFactors1 :=
  Diagonal.represents places_good5 (rs := [1, 34]) (orbSolveRows 1) (by decide +kernel)

theorem orbTests1 : ∀ k, Samples (r := 2) 100 (members orbTop1).get (Three.qcols k) 2 1 2 2 := by
  decide +kernel

theorem orbFront1 : Front (r := 2) (n := 3) (stab (table 1)) (members orbTop1) := by
  rw [orbParent 1 (by decide)]
  exact front_quad orbShape1 (t := 100) (by decide +kernel) orbTop1_ok.good orbTests1
    (by decide +kernel)


def orbFactors2 : Diagonal.Factors 3 :=
  ⟨LinearMap.pi ![coordForm 0 + coordForm 1,coordForm 0 + coordForm 2],LinearMap.pi ![coordForm 1,coordForm 2]⟩

theorem orbShape2 : Diagonal.Represents F2.s (front 3 2) orbFactors2 :=
  Diagonal.represents places_good5 (rs := [34, 516]) (orbSolveRows 2) (by decide +kernel)

theorem orbTests2 : ∀ k, Samples (r := 3) 12816 (members orbTop2).get (Three.qcols k) 7 4 1 7 := by
  decide +kernel

theorem orbFront2 : Front (r := 3) (n := 2) (stab (table 2)) (members orbTop2) := by
  rw [orbParent 2 (by decide)]
  exact front_quad orbShape2 (t := 12816) (by decide +kernel) orbTop2_ok.good orbTests2
    (by decide +kernel)


def orbFactors3 : Diagonal.Factors 3 :=
  ⟨LinearMap.pi ![coordForm 0,coordForm 1],LinearMap.pi ![coordForm 0,coordForm 2]⟩

theorem orbShape3 : Diagonal.Represents F3.s (front 3 2) orbFactors3 :=
  Diagonal.represents places_good5 (rs := [1, 64]) (orbSolveRows 3) (by decide +kernel)

theorem orbTests3 : ∀ k, Samples (r := 3) 58436 (members orbTop3).get (Three.qcols k) 7 6 3 7 := by
  decide +kernel

theorem orbFront3 : Front (r := 3) (n := 2) (stab (table 3)) (members orbTop3) := by
  rw [orbParent 3 (by decide)]
  exact front_quad orbShape3 (t := 58436) (by decide +kernel) orbTop3_ok.good orbTests3
    (by decide +kernel)


def orbFactors4 : Diagonal.Factors 3 :=
  ⟨LinearMap.pi ![coordForm 0 + coordForm 1,coordForm 0],LinearMap.pi ![coordForm 1,coordForm 2]⟩

theorem orbShape4 : Diagonal.Represents F4.s (front 3 2) orbFactors4 :=
  Diagonal.represents places_good5 (rs := [34, 4]) (orbSolveRows 4) (by decide +kernel)

theorem orbTests4 : ∀ k, Samples (r := 3) 38928 (members orbTop4).get (Three.qcols k) 5 6 7 5 := by
  decide +kernel

theorem orbFront4 : Front (r := 3) (n := 2) (stab (table 4)) (members orbTop4) := by
  rw [orbParent 4 (by decide)]
  exact front_quad orbShape4 (t := 38928) (by decide +kernel) orbTop4_ok.good orbTests4
    (by decide +kernel)


def orbFactors5 : Diagonal.Factors 4 :=
  ⟨LinearMap.pi ![coordForm 0,coordForm 2],LinearMap.pi ![coordForm 1,coordForm 3]⟩

theorem orbShape5 : Diagonal.Represents F5.s (front 4 1) orbFactors5 :=
  Diagonal.represents places_good5 (rs := [2, 1024]) (orbSolveRows 5) (by decide +kernel)

theorem orbTests5 : ∀ k, Samples (r := 4) 3930079296 (members orbTop5).get (Three.qcols k) 15 12 13 7 := by
  decide +kernel

theorem orbFront5 : Front (r := 4) (n := 1) (stab (table 5)) (members orbTop5) := by
  rw [orbParent 5 (by decide)]
  exact front_quad orbShape5 (t := 3930079296) (by decide +kernel) orbTop5_ok.good orbTests5
    (by decide +kernel)

theorem orbFront6 : Front (r := 2) (n := 3) (stab (table 6)) (members orbTop1) :=
  front_list (r := 2) (n := 3) (fun k => Three.encQ (Three.keep k)) orbStab6 (by decide +kernel)

theorem orbFront7 : Front (r := 2) (n := 3) (stab (table 7)) (members orbTop7) :=
  front_list (r := 2) (n := 3) (fun k => Three.encQ (Three.keep k)) orbStab7 (by decide +kernel)

theorem orbFront8 : Front (r := 2) (n := 3) (stab (table 8)) (members orbTop7) :=
  front_list (r := 2) (n := 3) (fun k => Three.encQ (Three.keep k)) orbStab8 (by decide +kernel)

theorem orbFront9 : Front (r := 2) (n := 3) (stab (table 9)) (members orbTop1) :=
  front_list (r := 2) (n := 3) (fun k => Three.encQ (Three.keep k)) orbStab9 (by decide +kernel)

theorem orbFront10 : Front (r := 3) (n := 2) (stab (table 10)) (members orbTop10) :=
  front_list (r := 3) (n := 2) Three.encA orbStab10 (by decide +kernel)

theorem orbFront11 : Front (r := 3) (n := 2) (stab (table 11)) (members orbTop3) :=
  front_list (r := 3) (n := 2) Three.encA orbStab11 (by decide +kernel)

#print axioms orbFront2
#print axioms orbFront5
#print axioms orbFront11
end Gruppen2048.Binary.Fourth.Layer.Pilot5222
