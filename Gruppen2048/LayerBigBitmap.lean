module

public import Gruppen2048.LayerBigPacket
public import Gruppen2048.CubicFoldMask

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {m b b' t t' h : ℕ} {M M' : List PQ} {l : Rays} {w : Wire} {g : ℕ → ℕ}

def labels (h : ℕ) (w : Wire) (l : Rays) (M : List PQ) :=
  M.map fun x => w.tag h x.1 x.2 l

def flags (g : ℕ → ℕ) (a : List ℕ) :=
  a.foldr (fun r b => (2^g r) ||| b) 0

abbrev Bitmap (h : ℕ) (w : Wire) (l : Rays) (g : ℕ → ℕ) (M : List PQ) (b t : ℕ) :=
  flags g (labels h w l M) = b ∧ largest (labels h w l M) = t

theorem flags_append (g : ℕ → ℕ) (xs ys : List ℕ) :
    flags g (xs ++ ys) = (flags g xs ||| flags g ys) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [flags,Nat.testBit_or,Bool.or_eq_true,Fold.testBit_foldr_pow,
    List.mem_append,or_and_right,exists_or]

theorem largest_append (xs ys : List ℕ) : largest (xs ++ ys) = max (largest xs) (largest ys) := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih => simp only [List.cons_append,largest,ih,max_assoc]

theorem Bitmap.join (hx : Bitmap h w l g M b t) (hy : Bitmap h w l g M' b' t') :
    Bitmap h w l g (M ++ M') (b ||| b') (max t t') := by
  unfold Bitmap labels at *
  rw [List.map_append,flags_append,largest_append,hx.1,hy.1,hx.2,hy.2]
  exact ⟨rfl,rfl⟩

theorem Bitmap.largest_tag (hx : Bitmap h w l g M b t) :
    largest (tags h M l w) = t := by
  rw [← hx.2]
  have he : {z | z ∈ tags h M l w} = {z | z ∈ labels h w l M} := by
    ext z
    simp [tags,labels]
  have hh := greatest (tags h M l w)
  rw [he] at hh
  exact hh.unique (greatest _)

theorem Bitmap.lower (hx : Bitmap h w l g M b t)
    (hb : (List.range m).all (fun i => b.testBit i) = true) :
    m ≤ (tags h M l w).length := by
  have ha (i : Fin m) : ∃ z ∈ tags h M l w, g z = i.val := by
    have hh := List.all_eq_true.mp hb i.val (List.mem_range.mpr i.isLt)
    rw [← hx.1,flags,Fold.testBit_foldr_pow] at hh
    simpa only [tags,List.mem_eraseDups,labels] using hh
  have he (i : Fin m) : ∃ j : Fin (tags h M l w).length, g ((tags h M l w).get j) = i.val := by
    obtain ⟨z,hz,hg⟩ := ha i
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact ⟨j,hg⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    rw [← hf i,← hf j,hij]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

#print axioms Bitmap.lower
#print axioms Bitmap.join


end Gruppen2048.Binary.Fourth.Layer.Big
