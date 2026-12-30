module

public import Gruppen2048.PcLayerRead
public import Gruppen2048.PcLayerSums
public import Gruppen2048.PcLayerRealize
public import Gruppen2048.PcNonemptyCombos

/-!
# Klassifikation über einem fest markierten Elternquotienten

Für eine Liste normierter Masken ist das verlängerte Profil äquivalent
zu einem endlichen Test aller nichtleeren Teilsummen. Für dieses Profil
ist die Menge der Teilsummen eine vollständige Invariante der Erweiterung
über dem fest markierten Elternquotienten.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {k : ℕ} {G K H : Type} [Group G] [Group K] [Group H]
  {φ : G →* H} {χ : K →* H} {rs : Code} {xs : List H} {b d : Fin k → ℕ}
  {p : List ℕ} {test : Code → ℕ → Bool}

def maskLines (b : Fin k → ℕ) : List ℕ :=
  (combos ((List.finRange k).map b)).tail

@[simp] theorem maskLines_get (l : List ℕ) : maskLines l.get = (combos l).tail := by
  rw [maskLines, List.map_get_finRange]

theorem MaskModel.projection (hb : MaskModel φ rs xs b) :
    Function.Surjective φ ∧ Nat.card φ.ker = 2^k := by
  obtain ⟨_,_,_,_,_,hs,hk,_⟩ := hb
  exact ⟨hs,hk⟩

variable [Finite G]

theorem MaskModel.shape_iff (hb : MaskModel φ rs xs b)
    (hp : Presents rs xs) (hh : HasShape H p) (hr : Ready p test rs) :
    HasShape G (p ++ [k]) ↔ (maskLines b).all (test rs) = true := by
  have : Finite H := hp.finite
  obtain ⟨D,_,e,z,ws,hs,hk,hc,hne,hall,hm,hread⟩ := hb
  rw [maskLines, all_combos_iff]
  exact hread.shape_iff hp hr hh hs hk hm hc hne hall _ (List.nodup_finRange _) List.mem_finRange

theorem MaskModel.line (hb : MaskModel φ rs xs b) (hp : Presents rs xs)
    (hbound : Bounded rs) (hn : ∀ i, b i ∈ normalBits rs) {a : ℕ} (ha : a ∈ maskLines b) :
    a ∈ normalBits rs ∧ HasLine φ rs xs a := by
  have : Finite H := hp.finite
  obtain ⟨D,_,e,z,ws,hs,hk,hc,hne,hall,hm,hread⟩ := hb
  obtain ⟨t,ht,ht',rfl⟩ := (mem_tail_combos_map b (List.finRange k) _).mp ha
  obtain ⟨N,hN,hle,hcard,v,hv,hq⟩ :=
    hread.quotient hp hbound hs hm hc hne hall t (ht.nodup (List.nodup_finRange _)) ht'
  refine ⟨maskSum_normal_of_realizes hbound hn t ⟨_,_,_,hq⟩,
    G ⧸ N,_,QuotientGroup.mk' N,QuotientGroup.lift N φ hle,_,v,fun _ => rfl,hq,?_,hv⟩
  rw [List.map_map]
  exact hm

theorem MaskModel.line_iff (hb : MaskModel φ rs xs b)
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    {a : ℕ} (ha : a ∈ normalBits rs) (ht : test rs a = true) :
    HasLine φ rs xs a ↔ a ∈ maskLines b := by
  constructor
  · intro h
    obtain ⟨D,_,e,z,ws,hs,hk,hc,hne,hall,hm,hread⟩ := hb
    exact (mem_tail_combos_map b (List.finRange k) a).mpr
      (hread.of_line hp hr hh hpos hs hm hall _ (List.nodup_finRange _) List.mem_finRange hn ha ht h)
  · exact fun h => (hb.line hp hr.1 hn h).2

variable [Finite K]

theorem MaskModel.compare_iff (hb : MaskModel φ rs xs b) (hd : MaskModel χ rs xs d)
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs) (hn' : ∀ i, d i ∈ normalBits rs)
    (hg : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k])) :
    (∃ e : K ≃* G, ∀ x, φ (e x) = χ x) ↔ ∀ a, a ∈ maskLines b ↔ a ∈ maskLines d := by
  have : Finite H := hp.finite
  obtain ⟨hs,hk⟩ := hb.projection
  rw [hg.layer_compare_iff hK hh hpos φ hs hk χ hd.projection.1 hp hr]
  constructor
  · intro h a
    constructor
    · intro ha
      obtain ⟨ha',hl⟩ := hb.line hp hr.1 hn ha
      have ht := List.all_eq_true.mp ((hb.shape_iff hp hh hr).mp hg) a ha
      exact (hd.line_iff hp hh hpos hr hn' ha' ht).mp ((h a ha' ht).mp hl)
    · intro ha
      obtain ⟨ha',hl⟩ := hd.line hp hr.1 hn' ha
      have ht := List.all_eq_true.mp ((hd.shape_iff hp hh hr).mp hK) a ha
      exact (hb.line_iff hp hh hpos hr hn ha' ht).mp ((h a ha' ht).mpr hl)
  · intro h a ha ht
    rw [hb.line_iff hp hh hpos hr hn ha ht, hd.line_iff hp hh hpos hr hn' ha ht]
    exact h a

end Gruppen2048.PC
