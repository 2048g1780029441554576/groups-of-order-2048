module

public import Gruppen2048.LayerFrame
public import Gruppen2048.CubicSolveClasses

/-! Skalares letztes Glied. Auf einem festen Elternteil werden die
Kopplungen in den skalaren kubischen Lösungsraum geschoben. Ihre
Bedingungen hängen dann nur von der Marke ab. Der Raum der dritten
Schicht muss genau ihr Bild enthalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third

variable {d e h : ℕ} {s : Family d e}

structure Tensor (s : Family d e) where
  t : solveSpace s
  c : Vec d →ₗ[F] solveSpace s

namespace Tensor

def core (m : Tensor s) : Submodule F (solveSpace s) :=
  Submodule.span F {m.t} ⊔ LinearMap.range m.c

theorem core_le (m : Tensor s) (U : Submodule F (solveSpace s)) :
    m.core ≤ U ↔ m.t ∈ U ∧ ∀ x, m.c x ∈ U := by
  rw [core,sup_le_iff,Submodule.span_singleton_le_iff_mem]
  exact and_congr_right fun _ => ⟨fun h x => h ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

def good (m : Tensor s) : Prop :=
  m.core ≠ ⊥ ∧
  (∀ v w, (m.c v).val.1 w = m.t.val.2 v w) ∧
  ∃ D : ActionData e e 1, (∀ w, D w w = 0) ∧
    ∀ v w, D (quad s v) w = m.t.val.2 v w + (m.c v).val.2 v w

variable (A : Datum d e h)

def row : (Vec h →ₗ[F] Vec 1) →ₗ[F] solveSpace A.s where
  toFun f := solveMap A.ok ((LinearMap.proj 0).comp f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_S (f : Vec h →ₗ[F] Vec 1) (w : Vec e) :
    (row A f).val.1 w = f (A.S w) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem row_B (f : Vec h →ₗ[F] Vec 1) (x : Vec d) (w : Vec e) :
    (row A f).val.2 x w = f (A.B x w) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem row_injective : Function.Injective (row A) := by
  intro f g he
  apply solve_values_ext A.full
  · intro w
    rw [← row_S,← row_S,he]
  · intro x w
    rw [← row_B,← row_B,he]

theorem row_range : LinearMap.range (row A) = LinearMap.range (solveMap A.ok) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨(LinearMap.proj 0).comp f,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨solveForm g,rfl⟩

theorem row_rank : Module.finrank F (LinearMap.range (row A)) = h := by
  rw [row_range,LinearMap.finrank_range_of_inj (solveMap_injective A.ok A.full),
    Subspace.dual_finrank_eq,Module.finrank_fin_fun]

def pack (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) : Tensor A.s :=
  ⟨row A T,(row A).comp C⟩

theorem pack_full (T : Vec h →ₗ[F] Vec 1) (C : ActionData d h 1) :
    Full T C ↔ (pack A T C).core ≠ ⊥ := by
  rw [full_iff_support,ne_eq,ne_eq,supportMap_range_eq_bot,← le_bot_iff,core_le]
  refine not_congr ?_
  simp only [Submodule.mem_bot,pack,LinearMap.comp_apply]
  have hz (f : Vec h →ₗ[F] Vec 1) : row A f = 0 ↔ ∀ z, f z = 0 := by
    rw [← map_zero (row A),(row_injective A).eq_iff]
    exact ⟨fun h z => by rw [h]; rfl,fun h => LinearMap.ext h⟩
  simp only [hz]

def ofNext (r : Next A 1) := pack A r.T r.C

theorem ofNext_injective : Function.Injective (ofNext A) := by
  intro r t he
  exact next_ext (row_injective A (congrArg Tensor.t he)) (LinearMap.ext fun v =>
    row_injective A (LinearMap.congr_fun (congrArg Tensor.c he) v))

theorem ofNext_good (r : Next A 1) : (ofNext A r).good := by
  refine ⟨(pack_full A _ _).mp r.full,?_,r.D,r.laws.alt,?_⟩
  · intro v w
    simpa only [ofNext,pack,LinearMap.comp_apply,row_S,row_B] using
      (show (row A (r.C v)).val.1 w = (row A r.T).val.2 v w by rw [row_S,row_B,r.laws.first])
  · intro v w
    simp only [ofNext,pack,LinearMap.comp_apply,row_B,r.laws.second]

theorem occurs (m : Tensor A.s) : (∃ r, ofNext A r = m) ↔
    m.good ∧ m.core ≤ LinearMap.range (row A) := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨ofNext_good A r, (core_le _ _).mpr ⟨⟨r.T,rfl⟩,fun v => ⟨r.C v,rfl⟩⟩⟩
  rintro ⟨⟨hn,hc,D,ha,hd⟩,hm⟩
  obtain ⟨hT,hC⟩ := (core_le _ _).mp hm
  obtain ⟨T,ht⟩ := hT
  let L := LinearEquiv.ofInjective (row A) (row_injective A)
  let C := L.symm.toLinearMap.comp (m.c.codRestrict _ hC)
  have he (v) : row A (C v) = m.c v :=
    congrArg Subtype.val (L.apply_symm_apply ((m.c.codRestrict _ hC) v))
  have eq : pack A T C = m := by
    unfold pack
    rw [ht,show (row A).comp C = m.c from LinearMap.ext he]
  have hf := (pack_full A T C).mpr (by rwa [eq])
  refine ⟨⟨T,C,D,hf,ha,?_,?_⟩,eq⟩
  · intro v w
    rw [← row_S,← row_B,ht,he,hc]
  · intro v w
    rw [← row_B,← row_B,ht,he,hd]

noncomputable def equivalence : Next A 1 ≃
    {m : Tensor A.s // m.good ∧ m.core ≤ LinearMap.range (row A)} :=
  (Equiv.ofInjective (ofNext A) (ofNext_injective A)).trans
    (Equiv.subtypeEquivRight (occurs A))

#print axioms ofNext_injective
#print axioms occurs
#print axioms equivalence
end Tensor
end Gruppen2048.Binary.Fourth.Layer.Switch
