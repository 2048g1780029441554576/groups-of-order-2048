module

public import Gruppen2048.CubicFoldCount

/-! Quadratische Koeffizienten mit Ziel im Raum der Paare.
Das Ziel besitzt keine fest gewählte Basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {d : ℕ}

abbrev ArrayQ (d : ℕ) := Pair d → Target d

def expand (a : ArrayQ d) (x : Vec d) : Target d :=
  ∑ p : Pair d, (x p.val.1 * x p.val.2) • a p

def extract (t : TensorFn d) (p : Pair d) : Target d :=
  let i := p.val.1
  let j := p.val.2
  if i = j then t (unit i) else tensorPol t (unit i) (unit j)

theorem expand_form (a : ArrayQ d) (U : Target d →ₗ[F] Vec 1) (x : Vec d) :
    U (expand a x) = diag (fun p => U (a p)) x := by
  simp only [expand,map_sum,map_smul,diag,bil]

theorem extract_form (t : TensorFn d) (U : Target d →ₗ[F] Vec 1) (p : Pair d) :
    U (extract t p) = columns (fun x => U (t x)) p := by
  simp only [extract,columns,tensorPol,pol]
  split <;> simp only [map_sub]

theorem expand_inside (a : ArrayQ d) : tensorIn (expand a) ⊤ :=
  fun U => ⟨_,Submodule.mem_top,fun x => (expand_form a U x).symm⟩

theorem form_ext {u v : Target d}
    (h : ∀ U : Target d →ₗ[F] Vec 1, U u = U v) : u = v := by
  exact Prod.ext (LinearMap.ext fun x => congrFun (h (fromField.comp (rowEvalForm x))) 0)
    (congrFun (h (fromField.comp rowSndForm)) 0)

theorem extract_expand (a : ArrayQ d) : extract (expand a) = a := by
  refine funext fun p => form_ext fun U => ?_
  rw [extract_form]
  simp only [expand_form,columns_diag]

theorem expand_extract (t : TensorFn d) (hq : tensorIn t ⊤) : expand (extract t) = t := by
  refine funext fun x => form_ext fun U => ?_
  obtain ⟨a,_,ha⟩ := hq U
  rw [expand_form]
  simp only [extract_form,← ha,columns_diag]

theorem expand_injective : Function.Injective (expand (d := d)) :=
  Function.LeftInverse.injective extract_expand

def expansion (d : ℕ) : ArrayQ d →ₗ[F] TensorFn d where
  toFun := expand
  map_add' a b := by
    funext x
    simp only [expand,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    simp only [expand,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

end Gruppen2048.Binary.Third.Pairing.Fold
