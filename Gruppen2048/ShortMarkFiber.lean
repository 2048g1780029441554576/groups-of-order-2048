module
public import Gruppen2048.PcBlockSize
public import Gruppen2048.Pc2231BaseTools

/-! Echte Fasern der Abbildung auf den Isomorphietyp von G/Pᵢ. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.PC.ShortMark
open TwoTwoThree

abbrev OfShape (p : List ℕ) := {t : T // profile t = p}

def Over (i : ℕ) (r : Code) (t : T) : Prop :=
  ∃ a : Law 2048, isoType a = t ∧ HasCode (Carrier a ⧸ series (Carrier a) i) r

abbrev Fiber (p : List ℕ) (i : ℕ) (r : Code) :=
  {t : OfShape p // Over i r t.val}

variable {p : List ℕ} {i j k l : ℕ} {r : Code} {rs : List Code} {G H : Type} [Group G] [Group H]

theorem over_iff (a : Law 2048) :
    Over i r (isoType a) ↔ HasCode (Carrier a ⧸ series (Carrier a) i) r := by
  refine ⟨?_,fun h => ⟨a,rfl,h⟩⟩
  rintro ⟨b,hb,hc⟩
  obtain ⟨e⟩ := (isoType_eq_iff _ _).mp hb
  exact hc.iso (QuotientGroup.congr _ _ e (series_iso e _))

theorem quotient_twice (h : i ≤ j) :
    HasCode ((G ⧸ series G j) ⧸ series (G ⧸ series G j) i) r ↔
      HasCode (G ⧸ series G i) r := by
  let f := QuotientGroup.mk' (series G j)
  have he := series_map f (QuotientGroup.mk'_surjective _) i
  let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient _ _ (series_antitone h))
  exact ⟨fun hc => hc.iso e,fun hc => hc.iso e.symm⟩

theorem piece_apart (h : Piece p k r rs) : rs.Pairwise Apart := by
  apply h.block.1.imp_of_mem
  intro u v hu _ hn G _ h₁ h₂
  obtain ⟨H,_,hh,hc⟩ := h.sound u hu
  obtain ⟨e⟩ := hc.equiv h₁
  obtain ⟨xs,hp⟩ := h₁
  let : Finite G := hp.finite
  exact hn (hh.iso e) ⟨xs,hp⟩ h₂

theorem piece_label {cs : List BasisLabel} [Finite G] (h : Piece p k r rs)
    (b : BasisBlocks (p ++ [k]) l rs cs) (hg : HasShape G ((p ++ [k]) ++ [l])) :
    HasCode (G ⧸ series G p.length) r ↔
      ∃ c ∈ cs, HasBasis (p ++ [k]) l G c := by
  rw [← quotient_twice (j := (p ++ [k]).length) (by simp)]
  constructor
  · intro hc
    obtain ⟨s,hs,hh⟩ := h.cover hg.layer_parent hc
    obtain ⟨rows,hb,hrows⟩ := b.block_of_mem hs
    obtain ⟨u,hu,hl⟩ := hb.cover hg hh
    exact ⟨(s,u),hrows u hu,hl⟩
  · rintro ⟨c,hc,hl⟩
    obtain ⟨s,hs,_,_,_,_,rfl⟩ := b.row_of_mem hc
    exact h.block.2 s hs hg.layer_parent (hl.parent hg)

set_option maxHeartbeats 1200000 in
theorem piece_count {n : ℕ} (h : Piece p k r rs) (b : BlockSize (p ++ [k]) l rs n)
    (hp : ∀ x ∈ (p ++ [k]) ++ [l], 0 < x) (hs : ((p ++ [k]) ++ [l]).sum = 11) :
    Nat.card (Fiber ((p ++ [k]) ++ [l]) p.length r) = n := by
  obtain ⟨cs,hb,rfl⟩ := b
  let q := (p ++ [k]) ++ [l]
  have hm (i : Fin cs.length) : cs.get i ∈ cs := List.mem_iff_get.mpr ⟨i,rfl⟩
  have lab (i : Fin cs.length) : ∃ t : Fiber q p.length r, ∃ a : Law 2048,
      isoType a = t.val.val ∧ HasShape (Carrier a) q ∧ HasBasis (p ++ [k]) l (Carrier a) (cs.get i) := by
    obtain ⟨G,_,hg,hc⟩ := hb.sound (hm i)
    have hcard : Nat.card G = 2048 := by
      have hh := shape_card hg
      rw [hs] at hh
      exact hh.trans rfl
    let : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨a,⟨e⟩⟩ := represented G hcard
    have hg' := shape_of_iso e.symm hg
    have hc' := hc.iso e.symm
    have hf := (piece_label h hb hg').mpr ⟨_,hm i,hc'⟩
    exact ⟨⟨⟨isoType a,(shape_iff_profile a q hp).mp hg'⟩,a,rfl,hf⟩,a,rfl,hg',hc'⟩
  choose f a ha hg hf using lab
  have inj : Function.Injective f := by
    intro i j he
    have ht : isoType (a i) = isoType (a j) :=
      (ha i).trans ((congrArg (fun t => t.val.val) he).trans (ha j).symm)
    obtain ⟨e⟩ := (isoType_eq_iff _ _).mp ht
    exact label_index_unique q cs (@HasBasis (p ++ [k]) l) (hb.pairwise (piece_apart h))
      (hg j) ((hf i).iso e) (hf j)
  have sur : Function.Surjective f := by
    rintro ⟨⟨t,ht⟩,a',he,hc⟩
    have ht' := (shape_iff_profile a' q hp).mpr (he.trans (rfl : t = t) ▸ ht)
    obtain ⟨c,hcm,hl⟩ := (piece_label h hb ht').mp hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hcm
    have heq := (isoType_eq_iff _ _).mpr (hb.unique (hm i) (hg i) ht' (hf i) hl)
    exact ⟨i,Subtype.ext (Subtype.ext ((ha i).symm.trans (heq.trans he)))⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm).trans (Nat.card_fin _)

#print axioms quotient_twice
#print axioms piece_count
end Gruppen2048.PC.ShortMark
