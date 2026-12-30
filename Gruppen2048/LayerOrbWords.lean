module

public import Gruppen2048.LayerOrbSmall

/-! Klassen aus wenigen Erzeugern. In den Batches sind die Köpfe und
die Konjugatoren Wörter und die Mitglieder explizite Spaltenlisten. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Support

variable {d n : ℕ} {H : Subgroup (First d)} [Finite H] {gs : List Mat} {bs : List Batch}

def WordProd (d : ℕ) (gs : List Mat) : List ℕ → Mat
  | [] => units d
  | i :: is => comp (gs[i]?.getD (units d)) (WordProd d gs is)

def IsMember (H : Subgroup (First d)) (p : Mat) :=
  mat d p ∈ H ∧ Encodes (mat d p) p

theorem member_of {P : First d} {u : Mat} (hp : P ∈ H) (he : Encodes P u) :
    IsMember H u := by
  unfold IsMember mat
  rw [pick_eq he]
  exact ⟨hp,he⟩

theorem word_mem (hg : ∀ u ∈ gs, IsMember H u) (is : List ℕ) :
    IsMember H (WordProd d gs is) := by
  induction is with
  | nil => exact member_of H.one_mem (units_ok d)
  | cons i is ih =>
    have hh : IsMember H (gs[i]?.getD (units d)) := by
      cases he : gs[i]? with
      | none => exact member_of H.one_mem (units_ok d)
      | some a => exact hg a (List.mem_of_getElem? he)
    exact member_of (H.mul_mem hh.1 ih.1) (comp_ok hh.2 ih.2)

def wordLines (d : ℕ) (gs : List Mat) (bs : List Batch) : List Line :=
  bs.map fun b => (WordProd d gs b.head,b.items.length)

def smallKey (a : Mat) := a.foldr (fun i z => i + 16*z) 0

def wordTest (d : ℕ) (gs : List Mat) (b : Batch) :=
  b.items.all fun x =>
    let t := WordProd d gs x.2
    decide (GoodMatrix d x.1) && decide (comp x.1 t = comp t (WordProd d gs b.head))

structure Library (d : ℕ) where
  gens : List Mat
  size : ℕ
  lines : List Line
  valid : ∀ (H : Subgroup (First d)) [Finite H], Nat.card H ≤ size →
    (∀ u ∈ gens, IsMember H u) → ValidRows H lines

theorem word_valid (hd : distinct 65536 0 ((members bs).map smallKey) = true)
    (ht : bs.all (wordTest d gs) = true)
    (hc : Nat.card H ≤ (members bs).length) (hg : ∀ u ∈ gs, IsMember H u) :
    ValidRows H (wordLines d gs bs) := by
  have hn := List.Nodup.of_map _ (distinct_ok _ _ _ hd).1
  have hitem (b) (hb : b ∈ bs) (x) (hx : x ∈ b.items) :
      IsMember H x.1 ∧ ∀ f, Invariant H f → f (mat d x.1) = f (mat d (WordProd d gs b.head)) := by
    have hu := List.all_eq_true.mp (show b.items.all _ = true from List.all_eq_true.mp ht b hb) x hx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
    have hy := word_mem hg b.head
    have hz := word_mem hg x.2
    have he := enc (r := d) hu.1
    have eq : mat d x.1 * mat d (WordProd d gs x.2) =
        mat d (WordProd d gs x.2) * mat d (WordProd d gs b.head) := by
      apply encodes_eq (comp_ok he hz.2)
      rw [hu.2]
      exact comp_ok hz.2 hy.2
    refine ⟨⟨?_,he⟩,fun _ hf => hf _ _ _ hz.1 eq⟩
    rw [← mul_inv_cancel_right (mat d x.1) (mat d (WordProd d gs x.2)),eq]
    exact H.mul_mem (H.mul_mem hz.1 hy.1) (H.inv_mem hz.1)
  have hm (p) (hp : p ∈ members bs) : IsMember H p := by
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hitem b hb x hx).1
  constructor
  · intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact word_mem hg b.head
  intro f hf
  let := Fintype.ofFinite H
  let g (i : Fin (members bs).length) : H := ⟨_,(hm _ ((members bs).get_mem i)).1⟩
  have hg' (i) : Encodes (g i).val ((members bs).get i) := (hm _ ((members bs).get_mem i)).2
  have hi : Function.Injective g := by
    intro i j he
    have hh := hg' i
    rw [he] at hh
    exact List.nodup_iff_injective_get.mp hn (enc_inj hh (hg' j))
  have hb : Function.Bijective g := ⟨hi,saturate _ hi (by rwa [Nat.card_fin])⟩
  have he : total H f = ((members bs).map fun u => f (mat d u)).sum := by
    rw [list_sum_fin]
    exact (Equiv.sum_comp (Equiv.ofBijective g hb) (fun u => f u.val)).symm
  rw [he,members,List.map_flatMap,flat_sum,wordLines,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb'
  rw [List.map_map]
  have hw : b.items.map ((fun u => f (mat d u)) ∘ Prod.fst) =
      b.items.map (fun _ => f (mat d (WordProd d gs b.head))) :=
    List.map_congr_left fun x hx => (hitem b hb' x hx).2 f hf
  rw [hw]
  simp [value]

def library (d : ℕ) (gs : List Mat) (bs : List Batch)
    (hd : distinct 65536 0 ((members bs).map smallKey) = true)
    (ht : bs.all (wordTest d gs) = true) : Library d :=
  ⟨gs,(members bs).length,wordLines d gs bs,fun _ _ => word_valid hd ht⟩

#print axioms library

end Gruppen2048.Binary.Fourth.Layer.Orb
