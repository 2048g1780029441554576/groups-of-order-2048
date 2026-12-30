module

public import Gruppen2048.QuarticExtension
public import Gruppen2048.CubicShape

/-! The fourth layer is the span of squares and commutators computed directly
from the cocycle on the cubic quotient. This also handles larger last layers. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers FactorModel
open scoped commutatorElement

variable {M : Type} [AddCommGroup M] {d e h k : ℕ} {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {s : Family d e}
    {u : L.Law B t} {f : Layers.Model u → Layers.Model u → V k}

abbrev Cover (hf : IsNormalizedCocycle f) := FactorModel.Model hf

def square (f : Layers.Model u → Layers.Model u → V k) (z : Vec h) : V k :=
  f (Layers.Model.lastElt u z) (Layers.Model.lastElt u z)

def bracket (f : Layers.Model u → Layers.Model u → V k) (z : Vec h)
    (x : Layers.Model u) : V k :=
  f (Layers.Model.lastElt u z) x / f x (Layers.Model.lastElt u z)

def values (f : Layers.Model u → Layers.Model u → V k) : Set (V k) :=
  Set.range (square f) ∪ {v | ∃ z x, bracket f z x = v}

def FullTop (f : Layers.Model u → Layers.Model u → V k) : Prop :=
  Subgroup.closure (values f) = ⊤

variable (hf : IsNormalizedCocycle f)

theorem square_eq (x : Cover hf) (z : Vec h) (hx : x.q = Layers.Model.lastElt u z) :
    x ^ 2 = inclusion hf (square f z) := by
  rw [sq]
  apply FactorModel.Model.ext
  · rw [mul_k,← sq,vector_sq,one_mul,hx,inclusion_k]
    rfl
  · rw [mul_q,← sq,hx,Layers.Model.last_square,inclusion_q]

theorem bracket_eq (x : Cover hf) (z : Vec h) (hx : x.q = Layers.Model.lastElt u z)
    (y : Cover hf) : ⁅x,y⁆ = inclusion hf (bracket f z y.q) := by
  have he : x * y = inclusion hf (bracket f z y.q) * (y * x) := by
    refine FactorModel.Model.ext ?_ ?_
    · simp only [mul_k,inclusion_k,inclusion_q,hf.one_left,mul_one,hx,bracket]
      rw [mul_comm y.k x.k,mul_left_comm,div_mul_cancel]
    · rw [mul_q,mul_q,mul_q,inclusion_q,one_mul,hx,Layers.Model.last_comm]
  rw [commutatorElement_def,he,← mul_assoc (inclusion hf _),mul_inv_cancel_right,mul_inv_cancel_right]

theorem lift_second (hu : Over u s) (hB : Full L.square B) (z : Vec h) :
    ∃ x ∈ series (Cover hf) 2, x.q = Layers.Model.lastElt u z := by
  have hm := Layers.Model.last_in_second hu hB z
  rw [← series_map (projection hf) (projection_surjective hf) 2] at hm
  exact Subgroup.mem_map.mp hm

theorem third_le_iff (hu : Over u s) (hB : Full L.square B) (R : Subgroup (Cover hf)) :
    series (Cover hf) 3 ≤ R ↔ ∀ v ∈ values f, inclusion hf v ∈ R := by
  rw [series_succ 2,sup_le_iff,Subgroup.closure_le,Subgroup.commutator_le]
  constructor
  · rintro ⟨hs,hc⟩ _ (⟨z,rfl⟩ | ⟨z,y,rfl⟩)
    · obtain ⟨x,hx,hq⟩ := lift_second hf hu hB z
      exact hs ⟨x,hx,square_eq hf x z hq⟩
    · obtain ⟨x,hx,hq⟩ := lift_second hf hu hB z
      rw [← show (FactorModel.lift hf y).q = y from rfl,← bracket_eq hf x z hq]
      exact hc _ hx _ (Subgroup.mem_top _)
  · intro hm
    have hl (x : Cover hf) (hx : x ∈ series (Cover hf) 2) :
        ∃ z, x.q = Layers.Model.lastElt u z := by
      have h := Subgroup.mem_map_of_mem (projection hf) hx
      rw [series_map _ (projection_surjective hf)] at h
      obtain ⟨z,hz⟩ := Layers.Model.second_in_last hu _ h
      exact ⟨z,hz.symm⟩
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := hl x hx
      change x ^ 2 ∈ R
      rw [square_eq hf x z hz]
      exact hm _ (Or.inl ⟨z,rfl⟩)
    · intro x hx y _
      obtain ⟨z,hz⟩ := hl x hx
      rw [bracket_eq hf x z hz y]
      exact hm _ (Or.inr ⟨z,y.q,rfl⟩)

theorem third_eq (hu : Over u s) (hB : Full L.square B) :
    series (Cover hf) 3 = (Subgroup.closure (values f)).map (inclusion hf) := by
  have he (R : Subgroup (Cover hf)) :
      series (Cover hf) 3 ≤ R ↔ (Subgroup.closure (values f)).map (inclusion hf) ≤ R := by
    rw [third_le_iff hf hu hB,Subgroup.map_le_iff_le_comap,Subgroup.closure_le]
    rfl
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem shape_iff [Finite M] (hu : Over u s) (hB : Full L.square B) :
    PC.HasShape (Cover hf) [d,e,h,k] ↔ FullTop f := by
  have hh := Layers.Model.shape hu hB
  have hk := (card_ker hf).trans (vector_card k)
  rw [show [d,e,h,k] = [d,e,h] ++ [k] from rfl,hh.layer_iff (projection hf)
    (projection_surjective hf) hk (fun x hx => ⟨ker_elementary hf vector_sq x hx,
      ker_le_center hf hx⟩)]
  change (projection hf).ker ≤ series (Cover hf) 3 ↔ _
  rw [third_eq hf hu hB,projection_ker,FullTop]
  constructor
  · intro he
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := Subgroup.mem_map.mp (he (MonoidHom.mem_range.mpr ⟨x,rfl⟩))
    exact (inclusion_injective hf hxy) ▸ hy
  · intro he
    rw [he,Subgroup.map_top]

theorem kernel_eq [Finite M] (hu : Over u s) (hB : Full L.square B) (ht : FullTop f) :
    (projection hf).ker = series (Cover hf) 3 :=
  PC.HasShape.layer_ker_eq (p := [d,e,h]) (k := k) ((shape_iff hf hu hB).mpr ht)
    (Layers.Model.shape hu hB) _ (projection_surjective hf) ((card_ker hf).trans (vector_card k))

end Gruppen2048.Binary.Fourth
