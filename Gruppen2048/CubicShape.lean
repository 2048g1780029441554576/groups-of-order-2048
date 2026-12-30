module

public import Gruppen2048.CubicSeries

/-! Die Multiplikationen mit vollem Bild realisieren die geforderte
Schichtfolge. Die Bedingung für die Existenz eines Faktorsystems ist
von den gewählten Hebungen unabhängig. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {M : Type} [AddCommGroup M] {d e h : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}

namespace Layers

theorem layer_card (L : Layers M e h) : Nat.card M = 2^e * 2^h := by
  choose r hr using L.surj
  let f : Vec e × Vec h → M := fun p => r p.1 + L.inc p.2
  have he (p : Vec e × Vec h) : L.proj (f p) = p.1 := by
    dsimp only [f]
    rw [map_add,hr,L.proj_inc,add_zero]
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ hxy
    have hh : x = y := (he _).symm.trans ((congrArg L.proj hxy).trans (he _))
    subst y
    exact Prod.ext rfl (L.inj (add_left_cancel (show r x + L.inc a = r x + L.inc b from hxy)))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := (L.exact (x-r (L.proj x))).mp (by rw [map_sub,hr,sub_self])
    refine ⟨(L.proj x,z),?_⟩
    change r (L.proj x) + L.inc z = x
    rw [hz]
    abel
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_prod,carrier_card_vec,carrier_card_vec]

namespace Model

variable {u : L.Law B t}

theorem first_card (hu : Over u s) (hf : Full L.square B) :
    Nat.card (series (Model u) 1) = 2^e * 2^h := by
  let f : M → series (Model u) 1 := fun a => ⟨_,kernel_in_first hu hf a⟩
  have hi : Function.Injective f := fun _ _ he => kernel_inj u (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨a,ha⟩ := first_in_kernel u _ g.property
    exact ⟨a,Subtype.ext ha⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans L.layer_card

theorem second_card (hu : Over u s) (hf : Full L.square B) :
    Nat.card (series (Model u) 2) = 2^h := by
  let f : Vec h → series (Model u) 2 := fun z => ⟨_,last_in_second hu hf z⟩
  have hi : Function.Injective f := fun _ _ he => last_inj u (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨z,hz⟩ := second_in_last hu _ g.property
    exact ⟨z,Subtype.ext hz⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans (carrier_card_vec h)

theorem shape (hu : Over u s) (hf : Full L.square B) : PC.HasShape (Model u) [d,e,h] := by
  intro i
  match i with
  | 0 => simp [Model.card,L.layer_card,pow_add]
  | 1 => simp [first_card hu hf,pow_add]
  | 2 => simp [second_card hu hf]
  | j + 3 =>
    rw [series_stays (Nat.le_add_left 3 j) (third_trivial hu),Subgroup.card_bot]
    simp

end Model

end Layers

theorem exists_model_iff (s : Family d e) (S : Vec e →ₗ[F] Vec h) (B : ActionData d e h)
    (hf : Full S B) :
    (∃ t, ∃ u : (standardLayers S).Law B t, Layers.Over u s ∧
      PC.HasShape (Layers.Model u) [d,e,h]) ↔ Compatible s S B := by
  constructor
  · rintro ⟨_,u,hu,_⟩
    exact Layers.compatible_of_cocycle u.cocycle hu
  · intro hc
    obtain ⟨t,u,hu⟩ := (Layers.over_iff (standardLayers S) s B).mpr hc
    exact ⟨t,u,hu,Layers.Model.shape hu hf⟩

end Gruppen2048.Binary.Third
