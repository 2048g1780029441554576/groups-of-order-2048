module

public import Gruppen2048.LayerNeutral
public import Gruppen2048.LayerRapid
public import Gruppen2048.LayerSeeds5222
public import Gruppen2048.LayerBase5222N0

/-! Die erste Identitätszeile. Alle Vergleiche beziehen sich auf die
wirklichen Vertreter und auf die in blocks5222 abgelegte Gleichung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing Probe Start

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

def unpairBits (n l : ℕ) : Vec (n+l) ≃ Vec n × Vec l where
  toFun x := (fun i => x (Fin.castAdd l i),fun j => x (Fin.natAdd n j))
  invFun y := Fin.append y.1 y.2
  left_inv x := by
    funext j
    cases j using Fin.addCases with
    | left i => exact Fin.append_left _ _ _
    | right i => exact Fin.append_right _ _ _
  right_inv y := Prod.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun i => Fin.append_right _ _ i)

namespace ANF.Spec

theorem comm {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (b : Spec d e h k)
    (hv : b.Valid r)
    (hl : eqw (b.lower (arg1 d e) (arg2 d e)) (b.lower (arg2 d e) (arg1 d e)) = true)
    (hu : eqw (b.upper (arg1 d e) (arg2 d e)) (b.upper (arg2 d e) (arg1 d e)) = true)
    (x y : Twist A.s) : b.term r x y = b.term r y x := by
  obtain ⟨v,hx,hy,_⟩ := inputs x y x
  have ha := read_eq v hl
  have hb := read_eq v hu
  rw [hv.low_eq,hv.low_eq,hx,hy] at ha
  rw [hv.high_eq,hv.high_eq,hx,hy] at hb
  exact carrier_ext ha hb

end ANF.Spec

namespace Pilot5222.F0

theorem cr_symm (x y : Vec 5) : cross s x y = cross s y x := by
  rw [cr,cr]
  funext i
  fin_cases i <;> simp [Sparse.ev,Sparse.evalRow,rows,mul_comm]

theorem abelian (u v : Twist s) : u*v = v*u := by
  refine Prod.ext ?_ (add_comm u.2 v.2)
  change u.1 + v.1 + cross s u.2 v.2 = v.1 + u.1 + cross s v.2 u.2
  rw [cr_symm,add_comm u.1]

theorem origin (u v : Twist s) : seed.start.t u v = seed.start.t v u := by
  exact Seed.comm (A:=frame.1) (r:=frame.2) abelian rfl seed
    (code.comm sound (by decide +kernel) (by decide +kernel)) u v

theorem kernel : J s 1 T C = LinearMap.range (lines 5 2) := by
  refine lines_J ?_ ?_ rfl
  · intro x y
    rw [motion_quad_add,cr_symm,twice,add_zero]
  · have hh : ∀ (i : Fin 4) j, T (unpack 2 i.val) j = unpack 2 i.val j := by decide +kernel
    intro z
    obtain ⟨i,rfl⟩ := (unpack_bijective 2).2 z
    exact funext (hh i)

theorem agree (x : Vec 6) : Eval.Holds Eval.pilot x ↔
    ∀ (i j : Fin 5), i < j →
      pol (slopeRead lowerCols restCols ((unpairBits 2 4) x).1 ((unpairBits 2 4) x).2)
        (unit i) (unit j) = 0 := by
  obtain ⟨y,rfl⟩ := (unpack_bijective 6).2 x
  erw [Eval.testCode_iff Eval.pilot (unpack 6 y.val)]
  simp only [Eval.testCode,funext_iff]
  revert y
  decide +kernel

theorem explained : seed.start.Explains 1 Eval.pilot := by
  refine neutral (r:=frame.2) seed.start Eval.pilot basis abelian rfl origin kernel
    (by decide +kernel) (unpairBits 2 4) ?_
  intro x
  erw [← slopeRead_eq lowerCols restCols basis]
  exact agree x

def i0 : I := ⟨0,by decide +kernel⟩
def j0 : Jobs i0 := ⟨0,by decide +kernel⟩

theorem row_zero : (o i0).Explains 1 (((block i0).entries.get j0).code) := explained

theorem fixed_zero : Nat.card (MulAction.fixedBy (Points frame.2) (1 : Sym frame.2)) = 1835008 :=
  (seed.start.explained_fixed 1 Eval.pilot_ok.1 explained).trans Eval.pilot_ok.2

#print axioms row_zero
#print axioms fixed_zero

end Pilot5222.F0
end Gruppen2048.Binary.Fourth.Layer
