module
public import Gruppen2048.FlatSDot

/-! Die bereits gezählten Bahnen trennen die Standardmodelle. -/
@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Mask

theorem val_inj (a b : Bits) (h : ∀ x, valQ (form a) x = valQ (form b) x) : a = b := by
  apply form_inj
  apply Third.diag_injective
  funext x
  exact Third.toField_inj (bool_inj (h x))

namespace Row
variable (c : Row)

def genes : List Word := shearGroup 5 (rank c) ++
  ((if mix c then [[(1,15)]] else []) ++ (if lin c then [[(0,15)]] else []))

abbrev Cell := Orbits 15 (genes c)
def orbit (a : Bits) : Cell c := Quot.mk _ a

theorem gene {g : Word} : g ∈ genes c ↔
    (∃ i j : D, rank c ≤ i.val ∧ i ≠ j ∧ g = shear 5 i.val j.val) ∨
    (mix c = true ∧ g = [(1,15)]) ∨ (lin c = true ∧ g = [(0,15)]) := by
  have hh : g ∈ shearGroup 5 (rank c) ↔
      ∃ i j : D, rank c ≤ i.val ∧ i ≠ j ∧ g = shear 5 i.val j.val := by
    simp only [shearGroup,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
      bne_iff_ne]
    constructor
    · rintro ⟨i,hi,j,⟨hj,hne⟩,rfl⟩
      have hk := List.mem_range.mp (List.mem_of_mem_drop hi)
      have hu : ∀ k : D, ∀ n : Fin 6, k.val ∈ (List.range 5).drop n.val → n.val ≤ k.val := by decide +kernel
      have hr : rank c ≤ i := hu ⟨i,hk⟩ ⟨rank c,by unfold rank; split <;> decide⟩ hi
      exact ⟨⟨i,hk⟩,⟨j,hj⟩,hr,fun h => hne (congrArg Fin.val h.symm),rfl⟩
    rintro ⟨i,j,hi,hne,rfl⟩
    have hu : ∀ k : D, ∀ n : Fin 6, n.val ≤ k.val → k.val ∈ (List.range 5).drop n.val := by
      decide +kernel
    exact ⟨i.val,hu i ⟨rank c,by omega⟩ hi,j.val,⟨j.isLt,fun h => hne (Fin.ext h.symm)⟩,rfl⟩
  rw [genes,List.mem_append,List.mem_append,hh]
  cases mix c <;> cases lin c <;> simp

theorem same (a : Bits) {g : Word} (h : g ∈ genes c) :
    orbit c a = orbit c (Mask.act 15 g a) := Quot.sound ⟨g,h,rfl⟩

theorem orbit_linear (L : Lin5) (hf : Fix (rank c) L) (a b : Bits)
    (h : ∀ x, valQ (form b) x = valQ (form a) (L x)) : orbit c a = orbit c b := by
  let P (M : Lin5) := ∀ u v : Bits, (∀ x, valQ (form v) x = valQ (form u) (M x)) →
    orbit c u = orbit c v
  suffices P L from this a b h
  apply gauss (rank c) P _ _ L hf
  · intro u v he
    exact congrArg (orbit c) (val_inj v u he).symm
  intro M i j hne hi hp u v he
  have hh := hp u (Mask.act 15 (shear 5 i.val j.val) v) (fun x => by
    rw [act_shear _ hne,he]; rfl)
  exact hh.trans (same c v ((gene c).mpr (Or.inl ⟨i,j,hi,hne,rfl⟩))).symm

theorem delta_std (x y : Bool) (z : X) (hy : y = true → mix c = true) :
    delta c x y (std c z) = ((x && mon z 0) ^^ (y && mon z 1)) := by
  rw [delta,std,(basic _ _ _).1,(basic _ _ _).2.1,mon₀,mon₁]
  cases y
  · simp
  have ht : two c = true := hy rfl
  simp [ht]

theorem translate (a : Bits) (x y : Bool) (hx : x = true → lin c = true)
    (hy : y = true → mix c = true) :
    ∃ b, orbit c a = orbit c b ∧ ∀ z, valQ (form b) z =
      (valQ (form a) z ^^ delta c x y (std c z)) := by
  have step₁ : ∃ b, orbit c a = orbit c b ∧ ∀ z, valQ (form b) z =
      (valQ (form a) z ^^ (x && mon z 0)) := by
    cases x
    · exact ⟨a,rfl,by simp⟩
    refine ⟨Mask.act 15 [(0,15)] a,same c _ ((gene c).mpr (.inr (.inr ⟨hx rfl,rfl⟩))),?_⟩
    intro z
    simpa using act_toggle a 0 z
  obtain ⟨b,hb,hb'⟩ := step₁
  cases y
  · refine ⟨b,hb,fun z => ?_⟩
    rw [delta_std _ _ _ _ hy,hb']
    simp
  refine ⟨Mask.act 15 [(1,15)] b,hb.trans (same c _ ((gene c).mpr (.inr (.inl ⟨hy rfl,rfl⟩)))),?_⟩
  intro z
  rw [show valQ (form (Mask.act 15 [(1,15)] b)) z = _ from act_toggle b 1 z,
    hb',delta_std _ _ _ _ hy,Bool.xor_assoc]
  simp

theorem orbit_of_iso (a b : Bits)
    (f : (data c (form b)).M ≃* (data c (form a)).M) : orbit c a = orbit c b := by
  obtain ⟨_,L,x,y,hx,hy,hL,he⟩ := standard_necessary f
  obtain ⟨v,hv,hh⟩ := translate c a x y hx hy
  exact hv.trans (orbit_linear c L ((keep c L).mp hL) v b
    (fun z => by rw [hh]; exact he z))

end Row
end Gruppen2048.Flat.S
