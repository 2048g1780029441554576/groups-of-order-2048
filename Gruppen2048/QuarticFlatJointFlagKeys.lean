module

public import Gruppen2048.QuarticFlatJointFlagWord
public import Gruppen2048.QuarticFlatJointOrbit

/-! Independent tests for the stable characters and the stable subspaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

variable {ls : List (List ℕ)} {a b : ℕ}

open Gruppen2048.Chain.Forest

def chars (d : ℕ) (gs : List ℕ) :=
  listMask ((List.range (2^d)).filter fun c => c != 0 && applyBits gs c == c)

def planes (d r : ℕ) (gs : List ℕ) (ls : List (List ℕ)) :=
  listMask ((List.range ls.length).filter fun j => sends d r gs ls[j]! ls[j]!)

def keys (d r : ℕ) (gs : List ℕ) (ls : List (List ℕ)) :=
  (List.range (ls.length * 2^d)).filter fun z =>
    (chars d gs).testBit (z % 2^d) && (planes d r gs ls).testBit (z / 2^d)

theorem keys_nodup (d r : ℕ) (gs : List ℕ) (ls : List (List ℕ)) :
    (keys d r gs ls).Nodup := List.nodup_range.filter _

theorem keys_mem (h : Catalog d r ls) (hg : DualColumns g gs) (z : ℕ) :
    z ∈ keys d r gs ls ↔ ∃ f : Flags g r, FlagWord ls f z := by
  simp only [keys,chars,planes,List.mem_filter,List.mem_range,Bool.and_eq_true,listMask_mem,
    bne_iff_ne,beq_iff_eq]
  have hb := Nat.mod_lt z (Nat.two_pow_pos d)
  constructor
  · rintro ⟨_,⟨_,hn,hc⟩,hj,hs⟩
    let C := covecOfVec (unpack d (z % 2^d))
    have hu : covecCode C = z % 2^d := covecCode_ofVec hb
    have hz : C ≠ 0 := by
      intro he
      rw [he,covec_zero] at hu
      exact hn hu.symm
    rw [← hu,character_ok hg] at hc
    obtain ⟨hh,hr,_⟩ := h.entry hj
    rw [sends_iff hg hh hh hr hr] at hs
    have hv (l) (hl : l ∈ factorSpan d ls[z / 2^d]!) : pullForm g l ∈ factorSpan d ls[z / 2^d]! := by
      rw [← hs]
      exact ⟨l,hl,rfl⟩
    obtain ⟨f,hf,he⟩ := flag_exists hz hc hr hv
    exact ⟨f,by rw [hf,hu],hj,he.symm⟩
  rintro ⟨f,hf⟩
  have hh := holds_self hg (FlagWord.span h hf)
  rw [holdsFactors,Bool.and_eq_true,beq_iff_eq,hf.1] at hh
  have hn : z % 2^d ≠ 0 := by
    intro he
    exact f.property.1 (Gruppen2048.Chain.Many.code_inj (hf.1.trans (he.trans (covec_zero _).symm)))
  exact ⟨(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mp hf.2.1,⟨hb,hn,hh.1⟩,hf.2.1,hh.2⟩

theorem keys_length (h : Catalog d r ls) (hg : DualColumns g gs) :
    (keys d r gs ls).length = Nat.card (Flags g r) := by
  let xs := keys d r gs ls
  choose L hL using fun i : Fin xs.length => (keys_mem h hg _).mp (xs.get_mem i)
  have hi : Function.Injective L := by
    intro x y he
    have hh := hL x
    rw [he] at hh
    exact (List.nodup_iff_injective_get.mp (keys_nodup d r gs ls)) (FlagWord.index h hh (hL y))
  have hs : Function.Surjective L := by
    intro f
    obtain ⟨z,hz⟩ := FlagWord.exists_index h f
    have hx : z ∈ xs := (keys_mem h hg _).mpr ⟨f,hz⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i,FlagWord.unique (hL i) hz⟩
  exact (Nat.card_fin xs.length).symm.trans (Nat.card_congr (Equiv.ofBijective L ⟨hi,hs⟩))

end Gruppen2048.Binary.Fourth.Flat.Joint
