module

public import Gruppen2048.CubicAllCount
public import Gruppen2048.Monomials

/-! Die Quellabbildungen werden spaltenweise zerlegt. Block null enthält
die Auswertung, die übrigen Blöcke den Verkettungsdefekt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

abbrev Blocks (k : ℕ) (V : Type) [AddCommGroup V] [Module F V] :=
  (Vec k →ₗ[F] V) × (Vec 0 →ₗ[F] V) × V

def spoke (i : Fin k) (v : V) : Vec k →ₗ[F] V where
  toFun x := x i • v
  map_add' x y := add_smul (x i) (y i) v
  map_smul' c x := mul_smul c (x i) v

def pin (k : ℕ) (v : V) : Blocks k V := (0,0,v)

def injectSlot (i : Fin k) (v : V) : Blocks k V := (spoke i v,0,0)

def rowAt (D : Blocks k V) (j : Fin (k+1)) : V :=
  Fin.cases D.2.2 (fun i => D.1 (unit i)) j

def flatten (C : V ≃ₗ[F] Vec m) (k : ℕ) : Blocks k V →ₗ[F] Vec ((k+1)*m) where
  toFun D n := C (rowAt D (finProdFinEquiv.symm n).1) (finProdFinEquiv.symm n).2
  map_add' X Y := by
    funext n
    simp only [Pi.add_apply, rowAt]
    cases (finProdFinEquiv.symm n).1 using Fin.cases <;> simp
  map_smul' a X := by
    funext n
    simp only [Pi.smul_apply, rowAt]
    cases (finProdFinEquiv.symm n).1 using Fin.cases <;> simp

theorem flatten_apply (C : V ≃ₗ[F] Vec m) (D : Blocks k V) (j : Fin (k+1)) (p : Fin m) :
    flatten C k D (finProdFinEquiv (j,p)) = C (rowAt D j) p := by
  change C (rowAt D (finProdFinEquiv.symm (finProdFinEquiv (j,p))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (j,p))).2 = _
  rw [Equiv.symm_apply_apply]

end Gruppen2048.Binary.Third.Pairing
