module

public import Gruppen2048.LayerRootRowSwitchCover

/-! Identify the lifted numerical orbits with the actual tensor orbits. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {mask : ℕ}

structure Valid (h : ℕ) (ws : List ℕ) (gs : List Root.PQ) (x : Row) : Prop where
  ix : x.ix < 2^ws.length
  nonzero : x.key ≠ 0
  lt : x.key < 2^(4*h)
  small : x.rank ≤ 3
  key : x.key = runCols ws x.ix
  rank : x.rank = boundedRank h (blocks h x.key)
  len : gs.length = x.images.length
  own : x.ix ∈ x.images
  order : (x.images.filter (· == x.ix)).length = x.order
  action : ∀ p ∈ gs.zip x.images, (p.2 < 2^ws.length ∧ runCols ws p.2 < 2^(4*h)) ∧
    maps h p.1 x.key (runCols ws p.2) = true

theorem Row.valid {x : Row} (hc : x.test h ws gs = true) : Valid h ws gs x := by
  simp only [Row.test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hi,hn,hl,hs⟩,hk⟩,hr⟩,he⟩,ho⟩,ht⟩,ha⟩ := hc
  exact ⟨hi,hn,hl,hs,hk,hr,he,ho,ht,ha⟩

theorem index_inj (h : ℕ) (hw : boundedRank (rays h).length ws = ws.length)
    {i j : ℕ} (hi : i < 2^ws.length) (hj : j < 2^ws.length)
    (he : runCols ws i = runCols ws j) : i = j := by
  let L := matrix (rays h).length ws.length ws
  have hd := LinearMap.finrank_range_add_finrank_ker L
  rw [boundedRank_eq,span_words] at hw
  change Module.finrank F (LinearMap.range L) = ws.length at hw
  rw [hw,Module.finrank_fin_fun] at hd
  have hin : Function.Injective L := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by omega))
  apply unpack_inj hi hj
  apply hin
  rw [show L = matrix (rays h).length ws.length ws from rfl,mul_eq,mul_eq,he]

structure Index (A : Datum 3 4 h) (ws : List ℕ) (gs : List Root.PQ) (xs : List Row) where
  positive : 0 < h
  dim : Module.finrank F (solveSpace A.s) = h
  positions : layout h
  space : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A)
  rank : boundedRank (rays h).length ws = ws.length
  lift : ∀ g ∈ gs, Root.Lift A g
  ok : ∀ x ∈ xs, Valid h ws gs x
  apart : xs.Pairwise Space.apart
  all : ∀ i, i < 2^ws.length → live h ws i = true → ∃ x ∈ xs, i ∈ x.images

theorem assemble (hh : 0 < h) (hd : Module.finrank F (solveSpace A.s) = h) (hl : layout h)
    (hc : LinearMap.range (code A) =
      Submodule.span F (Pairing.values (rays h).length ws) ∧ Function.Injective (code A))
    (hr : boundedRank (rays h).length ws = ws.length) (hg : ∀ g ∈ gs, Root.Lift A g)
    (hx : Certified h ws gs xs mask) (ht : Scanned h ws mask 0 (2^ws.length)) :
    Index A ws gs xs :=
  ⟨hh,hd,hl,hc,hr,hg,fun _ ha => Row.valid (hx.checked _ ha),hx.separated,by
    intro i hi hv
    rw [← covered_iff,hx.bits]
    exact ht i (Nat.zero_le _) (by simpa) hv⟩

namespace Index

variable (b : Index A ws gs xs)
include b

theorem realize {x : Row} (hx : x ∈ xs) :
    (interpret A x.key).good ∧ Module.finrank F (interpret A x.key).core = x.rank := by
  have v := b.ok x hx
  have hr : unpack (rays h).length x.key ∈ LinearMap.range (code A) := by
    rw [b.space.1,span_words,v.key]
    exact ⟨_,mul_eq _ _ _⟩
  obtain ⟨y,hy⟩ := hr
  have hn : code A y ≠ 0 := by
    rw [hy]
    intro he
    exact v.nonzero (unpack_inj (by rw [length]; exact v.lt) (by positivity)
      (he.trans (unpack_zero _).symm))
  obtain ⟨r,rfl⟩ := member_of_nonzero A y hn
  rw [← matches_word b.positions hy]
  exact ⟨Tensor.ofNext_good _ _,(Space.rank b.positions hy).trans v.rank.symm⟩

def mark (i : Fin xs.length) : Switch.Mark A.s :=
  ⟨interpret A (xs.get i).key,(b.realize (xs.get_mem i)).1⟩

theorem finrank (i : Fin xs.length) :
    Module.finrank F (b.mark i).val.core = (xs.get i).rank :=
  (b.realize (xs.get_mem i)).2

theorem small (i : Fin xs.length) : Module.finrank F (b.mark i).val.core ≤ 3 :=
  (b.finrank i).trans_le (b.ok _ (xs.get_mem i)).small

end Index

#print axioms index_inj
#print axioms assemble
#print axioms Index.realize
#print axioms Index.small

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
