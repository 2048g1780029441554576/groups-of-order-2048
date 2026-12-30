module

public import Gruppen2048.FifthTyp

/-! Die drei konkreten Moduln: 𝔽₂³, ℤ/4×ℤ/2 mit P₃ flach, ℤ/4×ℤ/2 mit P₃ zyklisch. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Sym

open PC Ext Descent State

abbrev F8 := ZMod 2 × ZMod 2 × ZMod 2
abbrev K8 := ZMod 4 × ZMod 2

def hom2 : ZMod 4 →+ ZMod 2 := psi.toAddMonoidHom

def gens3 {A : Type} (a b c : A) (p : ℕ) : A := if p = 0 then a else if p = 1 then b else c

def tabM (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ := tab2 l

/-- (z,p,n) -/
def tF : Typ F8 where
  E := ⟨gens3 (1,0,0) (0,1,0) (0,0,1),fun _ => 1,fun _ => by decide⟩
  z := (1,0,0)
  μ := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
  ν := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)
  pm := 2
  pn := 1
  zq := 1
  tw := true
  mat k := tab2 (match k with
    | 0 => [(0,1),(5,1),(10,1)] | 1 => [(0,1),(5,1),(9,1),(10,1)] | 2 => [(0,1),(4,1),(5,1),(10,1)] | _ => [(0,1),(5,1),(8,1),(10,1)])

/-- n = (1,0), p = (0,1), z = 2n -/
def tG : Typ K8 where
  E := ⟨gens3 (1,0) (0,1) 0,fun p => if p = 0 then 2 else if p = 1 then 1 else 0,fun p => by split_ifs <;> decide⟩
  z := (2,0)
  μ := hom2.comp (AddMonoidHom.fst _ _)
  ν := AddMonoidHom.snd _ _
  pm := 0
  pn := 1
  zq := 2
  tw := true
  mat k := tab2 (match k with
    | 0 => [(0,1),(5,1),(10,1)] | 1 => [(0,1),(1,1),(5,1),(10,1)] | 2 => [(0,1),(4,2),(5,1),(10,1)] | _ => [(0,3),(5,1),(10,1)])

/-- p = (1,0), n = (0,1), z = 2p -/
def tZ : Typ K8 where
  E := ⟨gens3 (1,0) (0,1) 0,fun p => if p = 0 then 2 else if p = 1 then 1 else 0,fun p => by split_ifs <;> decide⟩
  z := (2,0)
  μ := AddMonoidHom.snd _ _
  ν := hom2.comp (AddMonoidHom.fst _ _)
  pm := 1
  pn := 0
  zq := 2
  tw := false
  mat k := tab2 (match k with
    | 0 => [(0,1),(5,1),(10,1)] | 1 => [] | 2 => [(0,3),(5,1),(10,1)] | _ => [(0,1),(4,2),(5,1),(10,1)])

theorem pr3 {A : Type} [AddCommGroup A] (E : Md A) (x : ℕ → ZMod 4) : E.pr x = (x 0).val • E.g 0 + (x 1).val • E.g 1 + (x 2).val • E.g 2 := by
  simp [Md.pr,Finset.sum_range_succ]

theorem lt3 {P : ℕ → Prop} : (∀ p < 3, P p) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨h0,h1,h2⟩ p hp
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    exacts [h0,h1,h2]

theorem coreF : tF.Core := ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem coreG : tG.Core := ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem coreZ : tZ.Core := ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def twF : AddAut F8 where
  toFun a := (a.1,a.2.1+a.2.2,a.2.2)
  invFun a := (a.1,a.2.1+a.2.2,a.2.2)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

def twG : AddAut K8 where
  toFun a := (a.1,a.2+hom2 a.1)
  invFun a := (a.1,a.2+hom2 a.1)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

theorem goodF : tF.Good where
  toCore := coreF
  ok := ⟨by decide,fun x => by
    rw [pr3,lt3]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel,fun a => by
    refine ⟨fun p => if p = 0 then (a.1.val : ZMod 4) else if p = 1 then (a.2.1.val : ZMod 4) else (a.2.2.val : ZMod 4),?_⟩
    rw [pr3]; revert a; decide +kernel⟩
  rm := ⟨by decide,fun x => by rw [pr3]; generalize x 0 = a; generalize x 1 = b; change _ = psi (x 2); generalize x 2 = c; revert a b c; decide +kernel⟩
  rn := ⟨by decide,fun x => by rw [pr3]; generalize x 0 = a; change _ = psi (x 1); generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel⟩
  zc := by rw [pr3]; decide +kernel
  m0 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m1 _ := ⟨twF,by decide,by decide,by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel⟩
  m2 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m3 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel

theorem goodG : tG.Good where
  toCore := coreG
  ok := ⟨by decide,fun x => by
    rw [pr3,lt3]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel,fun a => by
    refine ⟨fun p => if p = 0 then a.1 else if p = 1 then (a.2.val : ZMod 4) else 0,?_⟩
    rw [pr3]; revert a; decide +kernel⟩
  rm := ⟨by decide,fun x => by rw [pr3]; change _ = psi (x 0); generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel⟩
  rn := ⟨by decide,fun x => by rw [pr3]; generalize x 0 = a; change _ = psi (x 1); generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel⟩
  zc := by rw [pr3]; decide +kernel
  m0 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m1 _ := ⟨twG,by decide,by decide,by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel⟩
  m2 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m3 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel

theorem goodZ : tZ.Good where
  toCore := coreZ
  ok := ⟨by decide,fun x => by
    rw [pr3,lt3]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel,fun a => by
    refine ⟨fun p => if p = 0 then a.1 else if p = 1 then (a.2.val : ZMod 4) else 0,?_⟩
    rw [pr3]; revert a; decide +kernel⟩
  rm := ⟨by decide,fun x => by rw [pr3]; generalize x 0 = a; change _ = psi (x 1); generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel⟩
  rn := ⟨by decide,fun x => by rw [pr3]; change _ = psi (x 0); generalize x 0 = a; generalize x 1 = b; generalize x 2 = c; revert a b c; decide +kernel⟩
  zc := by rw [pr3]; decide +kernel
  m0 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m1 h := absurd h (by decide)
  m2 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel
  m3 := by rw [FitsOut,lt3]; simp only [pr3]; decide +kernel

end Gruppen2048.Fifth.Sym
