module

public import Gruppen2048.CubicModel

/-! Die erzeugte zweite Schicht und die zentrale letzte Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

open scoped commutatorElement

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}
    {u : L.Law B t}

def members (H : Subgroup (Model u)) : AddSubgroup M where
  carrier := {a | kernelElt u a ∈ H}
  zero_mem' := H.one_mem
  add_mem' {a b} ha hb := by
    change kernelElt u (a+b) ∈ H
    rw [kernel_add]
    exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    change kernelElt u (-a) ∈ H
    rw [kernel_neg]
    exact H.inv_mem ha

theorem lift_square (u : L.Law B t) (x : Vec d) :
    (lift u x)^2 = kernelElt u (t x x) := by
  apply val_injective
  simp [sq,lift,extension,kernelElt,twice]

theorem first_surjects (hu : Over u s) (w : Vec e) :
    ∃ a : M, kernelElt u a ∈ series (Model u) 1 ∧ L.proj a = w := by
  let A := (members (series (Model u) 1)).map L.proj
  have he : AddSubgroup.closure (Set.range (quad s)) ≤ A := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    refine ⟨t x x,?_,hu x x⟩
    change kernelElt u (t x x) ∈ series (Model u) 1
    rw [← lift_square]
    simpa using pow_mem_series (lift u x) 1
  rw [quad_span] at he
  exact he (AddSubgroup.mem_top w)

theorem last_in_second (hu : Over u s) (hf : Full L.square B) (z : Vec h) :
    lastElt u z ∈ series (Model u) 2 := by
  let A := (members (series (Model u) 2)).comap L.inc
  suffices hh : ⊤ ≤ A from hh (AddSubgroup.mem_top z)
  rw [← show AddSubgroup.closure (Set.range L.square ∪ {z | ∃ x w, B x w = z}) = ⊤ from hf]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ (⟨w,rfl⟩ | ⟨x,w,rfl⟩)
  · obtain ⟨a,ha,rfl⟩ := first_surjects hu w
    change lastElt u (L.square (L.proj a)) ∈ series (Model u) (1+1)
    rw [← kernel_square,series_succ]
    exact (le_sup_left : _ ≤ _ ⊔ ⁅series (Model u) 1,(⊤ : Subgroup (Model u))⁆)
      (Subgroup.subset_closure ⟨_,ha,rfl⟩)
  · obtain ⟨a,ha,rfl⟩ := first_surjects hu w
    change lastElt u (B (lift u x).val.1 (L.proj a)) ∈ series (Model u) (1+1)
    rw [← kernel_comm,series_succ,Subgroup.commutator_comm]
    exact (le_sup_right : ⁅(⊤ : Subgroup (Model u)),series (Model u) 1⁆ ≤ _ ⊔ _)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) ha)

theorem second_in_last (hu : Over u s) (g : Model u) (hg : g ∈ series (Model u) 2) :
    ∃ z, lastElt u z = g := by
  apply (down_eq_one u hu g).mp
  have he : down u hu g ∈ (series (Model u) 2).map (down u hu) :=
    Subgroup.mem_map.mpr ⟨g,hg,rfl⟩
  rw [series_map _ (down_surjective u hu),twist_second] at he
  exact Subgroup.mem_bot.mp he

theorem third_trivial (hu : Over u s) : series (Model u) 3 = ⊥ := by
  apply (series_succ_eq_bot_iff 2).mpr
  constructor
  · intro g hg
    obtain ⟨z,rfl⟩ := second_in_last hu g hg
    exact last_square u z
  · intro g hg
    obtain ⟨z,rfl⟩ := second_in_last hu g hg
    exact Subgroup.mem_center_iff.mpr (last_comm u z)

theorem kernel_in_first (hu : Over u s) (hf : Full L.square B) (a : M) :
    kernelElt u a ∈ series (Model u) 1 := by
  obtain ⟨b,hb,he⟩ := first_surjects hu (L.proj a)
  obtain ⟨z,hz⟩ := (L.exact (a-b)).mp (by rw [map_sub,he,sub_self])
  have hm := series_antitone (G := Model u) (show 1 ≤ 2 by decide) (last_in_second hu hf z)
  rw [lastElt,hz] at hm
  have he' := (series (Model u) 1).mul_mem hm hb
  rwa [← kernel_add,sub_add_cancel] at he'

theorem first_in_kernel (u : L.Law B t) (g : Model u) (hg : g ∈ series (Model u) 1) :
    ∃ a, kernelElt u a = g := by
  let f : Model u →* Multiplicative (Vec d) := {
    toFun := fun x => Multiplicative.ofAdd x.val.1
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have he : series (Model u) 1 ≤ f.ker := by
    rw [series_one_eq]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    change x ^ 2 ∈ f.ker
    rw [MonoidHom.mem_ker,map_pow,sq]
    exact congrArg Multiplicative.ofAdd (twice x.val.1)
  have hz : g.val.1 = 0 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (he hg))
  exact ⟨g.val.2,val_injective (Prod.ext hz.symm rfl)⟩

end Gruppen2048.Binary.Third.Layers.Model
