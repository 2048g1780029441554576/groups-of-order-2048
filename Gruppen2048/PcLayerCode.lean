module

public import Gruppen2048.PcLayerModel

/-!
# Konkrete Präsentationen einer durch Masken beschriebenen Schicht

Ein Code genügt als Vertreter, wenn er über der Elterngruppe alle
eindimensionalen Faktoren der Maskenfamilie besitzt und die Kernordnung
stimmt. Der Vergleich mit einem realisierten Maskenmodell erzwingt dann
einen Isomorphismus über der Elterngruppe. So folgt auch das Profil des
Codes aus den Tests der eindimensionalen Faktoren.
-/

@[expose] public section

namespace Gruppen2048.PC

def ShowsLines (rs ss : Code) (bs : List ℕ) : Prop :=
  ∀ {H : Type} [Group H] {xs : List H}, Presents rs xs →
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : G →* H),
      HasCode G ss ∧ Function.Surjective φ ∧ Nat.card φ.ker = 2^bs.length ∧
        ∀ a ∈ (combos bs).tail, HasLine φ rs xs a

variable {G H K : Type} [Group G] [Group H] [Group K] {rs ss : Code}
  {φ : G →* H} {ψ : K →* H} {xs : List H} {p : List ℕ} {k : ℕ}
  {b d : Fin k → ℕ} {test : Code → ℕ → Bool}

private theorem order_layer (φ : G →* H) (hφ : Function.Surjective φ)
    (hk : Nat.card φ.ker = 2^k) : Nat.card G = Nat.card H * 2^k := by
  rw [φ.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv,hk]

theorem MaskModel.finite (hb : MaskModel φ rs xs b) (hp : Presents rs xs) : Finite G := by
  have : Finite H := hp.finite
  obtain ⟨hφ,hk⟩ := hb.projection
  exact Nat.finite_of_card_ne_zero (by
    rw [order_layer φ hφ hk]
    exact Nat.mul_ne_zero Nat.card_pos.ne' (Nat.two_pow_pos k).ne')

/-- Die Inklusion der Faktoren genügt, auch ohne Profilvoraussetzung
für die Gruppe K. -/
theorem MaskModel.iso_of_lines (hb : MaskModel φ rs xs b)
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    (ht : (maskLines b).all (test rs) = true)
    (χ : K →* H) (hχ : Function.Surjective χ) (hkχ : Nat.card χ.ker = 2^k)
    (hl : ∀ a ∈ maskLines b, HasLine χ rs xs a) :
    ∃ e : K ≃* G, ∀ x, φ (e x) = χ x := by
  have : Finite H := hp.finite
  have : Finite G := hb.finite hp
  obtain ⟨hφ,hk⟩ := hb.projection
  have hg := (hb.shape_iff hp hh hr).mpr ht
  obtain ⟨f,hf⟩ := hg.layer_factorization hh φ hφ hk χ hp hr fun a ha hat h =>
    hl a ((hb.line_iff hp hh hpos hr hn ha hat).mp h)
  have he : φ.comp f = χ := MonoidHom.ext hf
  have hcard := (order_layer χ hχ hkχ).trans (order_layer φ hφ hk).symm
  have hbij := hg.layer_bijective hh hpos φ hφ hk f (he.symm ▸ hχ) hcard
  exact ⟨MulEquiv.ofBijective f hbij,hf⟩

theorem ShowsLines.code (hshow : ShowsLines rs ss ((List.finRange k).map b))
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    (ht : (maskLines b).all (test rs) = true) (hb : MaskModel ψ rs xs b) :
    HasCode K ss := by
  obtain ⟨G,_,_,φ,hcode,hφ,hk,hl⟩ := hshow hp
  rw [List.length_map,List.length_finRange] at hk
  obtain ⟨e,_⟩ := hb.iso_of_lines hp hh hpos hr hn ht φ hφ hk hl
  exact hcode.iso e

theorem ShowsLines.sound (hshow : ShowsLines rs ss ((List.finRange k).map b))
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    (ht : (maskLines b).all (test rs) = true) :
    ∃ (G : Type) (_ : Group G), HasShape G (p ++ [k]) ∧ HasCode G ss := by
  obtain ⟨G,_,_,φ,hb⟩ := hp.realize_masks hr.1 b hn
  exact ⟨G,_,(hb.shape_iff hp hh hr).mpr ht,hshow.code hp hh hpos hr hn ht hb⟩

/-- Auch eine andere Maskenfamilie mit denselben oder mehr Faktoren
wird durch den gegebenen Code dargestellt. -/
theorem ShowsLines.cover (hshow : ShowsLines rs ss ((List.finRange k).map b))
    (hp : Presents rs xs) (hh : HasShape H p) (hpos : 0 < p.length)
    (hr : Ready p test rs) (hn : ∀ i, b i ∈ normalBits rs)
    (ht : (maskLines b).all (test rs) = true) (hd : MaskModel ψ rs xs d)
    (hnd : ∀ i, d i ∈ normalBits rs) (hsub : ∀ a ∈ maskLines b, a ∈ maskLines d) :
    HasCode K ss := by
  obtain ⟨G,_,_,φ,hb⟩ := hp.realize_masks hr.1 b hn
  have : Finite K := hd.finite hp
  obtain ⟨hψ,hk⟩ := hd.projection
  obtain ⟨e,_⟩ := hb.iso_of_lines hp hh hpos hr hn ht ψ hψ hk
    fun a ha => (hd.line hp hr.1 hnd (hsub a ha)).2
  exact (hshow.code hp hh hpos hr hn ht hb).iso e.symm

theorem ShowsLines.of_list {bs : List ℕ} (hshow : ShowsLines rs ss bs) :
    ShowsLines rs ss ((List.finRange bs.length).map bs.get) := by
  rw [List.map_get_finRange]
  exact hshow

end Gruppen2048.PC
