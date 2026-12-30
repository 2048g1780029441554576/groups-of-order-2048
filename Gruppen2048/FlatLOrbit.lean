module
public import Gruppen2048.FlatLLoops

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

open Mask
set_option linter.concreteInstances false

theorem Fits.by_script {s : Node} {c : Row} {a : Bits} {d : Data 4} {w : Script}
    (h : Fits s (form a) d) (hi : idx s = idx (start c)) (hw : Matches c s w) :
    d.Linear (root c (form (Mask.act 10 (codes w) a))) := by
  obtain ⟨hd,L,hL,hq⟩ := h
  refine ⟨(hd.trans hi).symm,(substL w).trans L,fun x => ?_,fun x => ?_⟩
  · rw [LinearEquiv.trans_apply,hL]
    exact (hw.ok x).1.symm
  change valQ (form (Mask.act 10 (codes w) a)) x = d.qval (L (substL w x))
  rw [hq,script_act,(hw.ok x).2]

namespace Row
variable (c : Row)

def genes : List Word := shearGroup 4 (rank c) ++ (extras (kind c)).map codes

abbrev Cell := Orbits 10 (genes c)
def orbit (a : Bits) : Cell c := Quot.mk _ a

theorem gene {g : Word} : g ∈ genes c ↔
    (∃ i j : D, rank c ≤ i.val ∧ i ≠ j ∧ g = shear 4 i.val j.val) ∨
    (∃ w ∈ extras (kind c), codes w = g) := by
  have hh : g ∈ shearGroup 4 (rank c) ↔
      ∃ i j : D, rank c ≤ i.val ∧ i ≠ j ∧ g = shear 4 i.val j.val := by
    simp only [shearGroup,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
      bne_iff_ne]
    constructor
    · rintro ⟨i,hi,j,⟨hj,hne⟩,rfl⟩
      have hk := List.mem_range.mp (List.mem_of_mem_drop hi)
      have hu : ∀ k : D, ∀ n : Fin 5, k.val ∈ (List.range 4).drop n.val → n.val ≤ k.val := by decide +kernel
      have hr : rank c ≤ i := hu ⟨i,hk⟩ ⟨rank c,by have := (start_ok c).2.2.2; omega⟩ hi
      exact ⟨⟨i,hk⟩,⟨j,hj⟩,hr,fun h => hne (congrArg Fin.val h.symm),rfl⟩
    rintro ⟨i,j,hi,hne,rfl⟩
    have hu : ∀ k : D, ∀ n : Fin 5, n.val ≤ k.val → k.val ∈ (List.range 4).drop n.val := by
      decide +kernel
    exact ⟨i.val,hu i ⟨rank c,by omega⟩ hi,j.val,⟨j.isLt,fun h => hne (Fin.ext h.symm)⟩,rfl⟩
  rw [genes,List.mem_append,hh,List.mem_map]

theorem same (a : Bits) {g : Word} (h : g ∈ genes c) :
    orbit c a = orbit c (Mask.act 10 g a) := Quot.sound ⟨g,h,rfl⟩

theorem orbit_linear (L : Lin4) (hf : Fix (rank c) L) (a b : Bits)
    (h : ∀ x, valQ (form b) x = valQ (form a) (L x)) : orbit c a = orbit c b := by
  let P (M : Lin4) := ∀ u v : Bits, (∀ x, valQ (form v) x = valQ (form u) (M x)) →
    orbit c u = orbit c v
  suffices P L from this a b h
  apply gauss (rank c) P _ _ L hf
  · intro u v he
    exact congrArg (orbit c) (val_inj v u he).symm
  intro M i j hne hi hp u v he
  have hh := hp u (Mask.act 10 (shear 4 i.val j.val) v) (fun x => by
    rw [act_shear _ hne,he]; rfl)
  exact hh.trans (same c v ((gene c).mpr (Or.inl ⟨i,j,hi,hne,rfl⟩))).symm


theorem fixes (L : Lin4) : (∀ x, std (start c) x = std (start c) (L x)) ↔ Fix (rank c) L := by
  rw [keep,(start_ok _).1]

variable [LayerFacts] [MoveFacts]

theorem orbit_of_iso (a b : Bits)
    (f : (root c (form b)).M ≃* (root c (form a)).M) : orbit c a = orbit c b := by
  obtain ⟨s,hs,h⟩ := from_root f
  have hh := self_script s
  rw [hs] at hh
  obtain ⟨w,hw,hm⟩ := hh h.same_image
  obtain ⟨_,L,hL,hq⟩ := h.by_script h.same_image.1 hm
  have he : orbit c a = orbit c (Mask.act 10 (codes w) a) := by
    rcases List.mem_cons.mp hw with rfl|hw
    · rfl
    exact same c a ((gene c).mpr (.inr ⟨_,hw,rfl⟩))
  exact he.trans (orbit_linear c L ((fixes c _).mp hL) b _ hq).symm

theorem edge_iso {a b : Bits} (h : edge 10 (genes c) a b) :
    Nonempty ((root c (form b)).M ≃* (root c (form a)).M) := by
  obtain ⟨g,hg,rfl⟩ := h
  rcases (gene c).mp hg with ⟨i,j,hi,hij,rfl⟩|⟨w,hw,rfl⟩
  · exact Data.linear_iso ⟨rfl,transv i j hij,(fixes c _).mpr (transv_fix hij hi),act_shear a hij⟩
  obtain ⟨s,hs,hi,hm⟩ := script_node c w hw
  obtain ⟨d,hd,hf⟩ := reach s (form a)
  rw [hs] at hf
  obtain ⟨f⟩ := hf
  obtain ⟨e⟩ := Data.linear_iso (hd.by_script hi hm)
  exact ⟨e.trans f⟩

end Row

end Gruppen2048.Flat.L
