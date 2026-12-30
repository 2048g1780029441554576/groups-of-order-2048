module

public import Gruppen2048.CubicMotionMap
public import Gruppen2048.CubicDatum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Der Lösungsraum der skalaren kubischen Bedingung. Jedes Funktional
auf der letzten Schicht macht aus einem verträglichen Paar (S,B) eine
skalare Lösung. Verträgliche Paare sind dasselbe wie lineare Abbildungen
des Dualraums der letzten Schicht in den Lösungsraum, und die
Erzeugungsbedingung ist genau deren Injektivität. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {d e h : ℕ}

/-- Paare aus einer Quadratabbildung und einer Wirkung mit skalaren Werten. -/
abbrev Scalars (d e : ℕ) := (Vec e →ₗ[F] Vec 1) × ActionData d e 1

/-- Der Lösungsraum T(q): Compatible mit h = 1. -/
def solveSpace (s : Family d e) : Submodule F (Scalars d e) where
  carrier := {p | Compatible s p.1 p.2}
  zero_mem' := by
    intro x y
    simp
  add_mem' {p q} hp hq := by
    intro x y
    have h := congrArg₂ (· + ·) (hp x y) (hq x y)
    simp only [add_zero] at h
    rw [← h]
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
    abel
  smul_mem' c p hp := by
    intro x y
    have h := congrArg (c • ·) (hp x y)
    simp only [smul_zero] at h
    rw [← h]
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,smul_add]

theorem mem_solveSpace (s : Family d e) (p : Scalars d e) :
    p ∈ solveSpace s ↔ Compatible s p.1 p.2 := Iff.rfl

/-- Ein Funktional als Abbildung in den eindimensionalen Vektorraum. -/
def solveForm (f : Module.Dual F (Vec h)) : Vec h →ₗ[F] Vec 1 := LinearMap.pi fun _ => f

theorem solveForm_apply (f : Module.Dual F (Vec h)) (v : Vec h) (i : Fin 1) :
    solveForm f v i = f v := rfl

/-- Anwendung aller Funktionale der letzten Schicht auf (S,B). -/
def solvePair (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    Module.Dual F (Vec h) →ₗ[F] Scalars d e where
  toFun f := ((solveForm f).comp S,
    { toFun := fun x => (solveForm f).comp (B x)
      map_add' := fun x y => by rw [map_add,LinearMap.comp_add]
      map_smul' := fun c x => by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply] })
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solvePair_fst (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (f : Module.Dual F (Vec h)) (w : Vec e) (i : Fin 1) :
    (solvePair S B f).1 w i = f (S w) := rfl

theorem solvePair_snd (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (f : Module.Dual F (Vec h)) (x : Vec d) (w : Vec e) (i : Fin 1) :
    (solvePair S B f).2 x w i = f (B x w) := rfl

/-- Verträglichkeit prüft man an allen Funktionalen. -/
theorem compatible_iff_solve (s : Family d e) (S : Vec e →ₗ[F] Vec h)
    (B : ActionData d e h) :
    Compatible s S B ↔ ∀ f, solvePair S B f ∈ solveSpace s := by
  have key (f : Module.Dual F (Vec h)) (x y : Vec d) (i : Fin 1) :
      ((solvePair S B f).1 (cross s x y + cross s y x) +
        ((solvePair S B f).2 x (cross s x y + cross s y x) +
          (solvePair S B f).2 y (quad s x))) i =
      f (S (cross s x y + cross s y x) +
        (B x (cross s x y + cross s y x) + B y (quad s x))) := by
    rw [map_add f,map_add f]
    rfl
  constructor
  · intro hc f x y
    funext i
    rw [key,hc x y,map_zero]
    rfl
  · intro hc x y
    funext j
    have hh := congrFun (hc (LinearMap.proj j) x y) 0
    rw [key] at hh
    exact hh

/-- Die Erzeugungsbedingung ist die Injektivität auf den Funktionalen. -/
theorem full_iff_solve (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h) :
    Full S B ↔ Function.Injective (solvePair S B) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hf f hz
    have hle : AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}) ≤
        f.toAddMonoidHom.ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
      · exact congrFun (LinearMap.congr_fun (congrArg Prod.fst hz) w) 0
      · exact congrFun (LinearMap.congr_fun
          (LinearMap.congr_fun (congrArg Prod.snd hz) x) w) 0
    rw [show AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}) = ⊤ from hf] at hle
    exact LinearMap.ext fun v => hle (AddSubgroup.mem_top v)
  · intro hi
    let W : Submodule F (Vec h) := AddSubgroup.toZModSubmodule 2
      (AddSubgroup.closure (Set.range S ∪ {z | ∃ x w, B x w = z}))
    have hW : W = ⊤ := by
      by_contra hn
      obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hn)
      refine hf (hi f ?_)
      apply Prod.ext
      · refine LinearMap.ext fun w => funext fun i => ?_
        exact hle (AddSubgroup.subset_closure (Or.inl ⟨w,rfl⟩))
      · refine LinearMap.ext fun x => LinearMap.ext fun w => funext fun i => ?_
        exact hle (AddSubgroup.subset_closure (Or.inr ⟨x,w,rfl⟩))
    refine (AddSubgroup.eq_top_iff' _).mpr fun v => ?_
    have hv : v ∈ W := hW ▸ Submodule.mem_top
    exact hv

/-- Rückgewinnung der Quadratabbildung aus den skalaren Lösungen. -/
def solveS (g : Module.Dual F (Vec h) →ₗ[F] Scalars d e) : Vec e →ₗ[F] Vec h :=
  LinearMap.pi fun i => (LinearMap.proj 0).comp (g (LinearMap.proj i)).1

/-- Rückgewinnung der Wirkung aus den skalaren Lösungen. -/
def solveB (g : Module.Dual F (Vec h) →ₗ[F] Scalars d e) : ActionData d e h where
  toFun x := LinearMap.pi fun i => (LinearMap.proj 0).comp ((g (LinearMap.proj i)).2 x)
  map_add' x y := by
    refine LinearMap.ext fun w => funext fun i => ?_
    change (g (LinearMap.proj i)).2 (x+y) w 0 = _
    rw [map_add]
    rfl
  map_smul' c x := by
    refine LinearMap.ext fun w => funext fun i => ?_
    change (g (LinearMap.proj i)).2 (c • x) w 0 = _
    rw [map_smul]
    rfl

theorem dual_expand (f : Module.Dual F (Vec h)) :
    f = ∑ i, f (unit i) • (LinearMap.proj i : Module.Dual F (Vec h)) := by
  refine LinearMap.ext fun v => ?_
  have hv : (∑ i, v i • unit i) = v := by
    funext j
    simp [Finset.sum_apply,unit]
  rw [LinearMap.sum_apply]
  conv_lhs => rw [← hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,smul_eq_mul,mul_comm]

/-- Zwei lineare Abbildungen auf dem Dualraum stimmen überein, wenn sie auf
den Koordinaten übereinstimmen. -/
theorem dual_map_ext {W : Type} [AddCommGroup W] [Module F W]
    {g k : Module.Dual F (Vec h) →ₗ[F] W}
    (hg : ∀ i, g (LinearMap.proj i) = k (LinearMap.proj i)) : g = k := by
  refine LinearMap.ext fun f => ?_
  rw [dual_expand f,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,hg]

/-- Paare (S,B) sind lineare Abbildungen des Dualraums in die skalaren Paare. -/
def solveEquiv (d e h : ℕ) :
    ((Vec e →ₗ[F] Vec h) × ActionData d e h) ≃
      (Module.Dual F (Vec h) →ₗ[F] Scalars d e) where
  toFun p := solvePair p.1 p.2
  invFun g := (solveS g,solveB g)
  left_inv _ := rfl
  right_inv g := by
    refine dual_map_ext (W := Scalars d e) fun i => Prod.ext ?_ ?_
    · refine LinearMap.ext fun w => funext fun j => ?_
      rw [Subsingleton.elim j 0]
      rfl
    · refine LinearMap.ext fun x => LinearMap.ext fun w => funext fun j => ?_
      rw [Subsingleton.elim j 0]
      rfl

/-- Die skalaren Lösungen eines verträglichen Paares. -/
def solveMap {s : Family d e} {S : Vec e →ₗ[F] Vec h} {B : ActionData d e h}
    (hc : Compatible s S B) : Module.Dual F (Vec h) →ₗ[F] solveSpace s :=
  (solvePair S B).codRestrict _ ((compatible_iff_solve s S B).mp hc)

theorem solveMap_injective {s : Family d e} {S : Vec e →ₗ[F] Vec h} {B : ActionData d e h}
    (hc : Compatible s S B) (hf : Full S B) : Function.Injective (solveMap hc) := by
  intro f g he
  exact (full_iff_solve S B).mp hf (congrArg Subtype.val he)

instance scalars_finite (d e : ℕ) : Finite (Scalars d e) := by
  have : Finite (Vec e →ₗ[F] Vec 1) := Module.finite_of_finite F
  have : Finite (ActionData d e 1) := Module.finite_of_finite F
  infer_instance

instance solve_finite (s : Family d e) : Module.Finite F (solveSpace s) := inferInstance

instance solve_free (s : Family d e) : Module.Free F (solveSpace s) :=
  @Module.Free.of_divisionRing F (solveSpace s) _
    (@Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace s)) _

instance solve_sub_free (s : Family d e) (U : Submodule F (solveSpace s)) : Module.Free F U :=
  @Module.Free.of_divisionRing F U _
    (@Submodule.addCommGroup F (solveSpace s) _
      (@Submodule.addCommGroup F (Scalars d e) _ Prod.instAddCommGroup _ (solveSpace s)) _ U) _

/-- Lineare Wachstumsschranke der Klasse 3. -/
theorem solve_bound {s : Family d e} {S : Vec e →ₗ[F] Vec h} {B : ActionData d e h}
    (hc : Compatible s S B) (hf : Full S B) : h ≤ Module.finrank F (solveSpace s) := by
  have hh := LinearMap.finrank_le_finrank_of_injective (solveMap_injective hc hf)
  rwa [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin] at hh

/-- Umkehrung: Ab dieser Dimension gibt es ein verträgliches erzeugendes Paar. -/
theorem solve_exists_iff (s : Family d e) (h : ℕ) :
    (∃ (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h), Compatible s S B ∧ Full S B) ↔
      h ≤ Module.finrank F (solveSpace s) := by
  constructor
  · rintro ⟨S,B,hc,hf⟩
    exact solve_bound hc hf
  · intro hh
    have hd : Module.finrank F (Module.Dual F (Vec h)) ≤ Module.finrank F (solveSpace s) := by
      rwa [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin]
    obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp hd
    let k := (solveSpace s).subtype.comp g
    obtain ⟨p,hp⟩ := (solveEquiv d e h).surjective k
    have hp' : solvePair p.1 p.2 = k := hp
    refine ⟨p.1,p.2,(compatible_iff_solve _ _ _).mpr ?_,(full_iff_solve _ _).mpr ?_⟩
    · intro f
      rw [hp']
      exact (g f).property
    · rw [hp']
      exact Subtype.val_injective.comp hg

namespace Datum

theorem solve_bound (A : Datum d e h) : h ≤ Module.finrank F (solveSpace A.s) :=
  Third.solve_bound A.ok A.full

end Datum

end Gruppen2048.Binary.Third
