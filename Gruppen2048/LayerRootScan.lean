module

public import Gruppen2048.LayerRootAction
public import Gruppen2048.LayerRootSort

/-! A linear certificate of the number of images with a sort to detect collisions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n : ℕ} {s : Family d e} {M : List PQ} {l : Rays} {rows : List Wire}

def tags (h : ℕ) (M : List PQ) (l : Rays) (w : Wire) :=
  (M.map fun x => w.tag h x.1 x.2 l).eraseDups

def Scan (h n : ℕ) (M : List PQ) (l : Rays) (rows : List Wire) :=
  let a := rows.flatMap (tags h M l)
  Nat.ble n a.length && Moment.ascending (order 24 a)

theorem scanned (hs : Scan h n M l rows = true) :
    n ≤ (rows.flatMap (tags h M l)).length ∧ (rows.flatMap (tags h M l)).Nodup := by
  obtain ⟨hl,ha⟩ := Bool.and_eq_true_iff.mp hs
  exact ⟨Nat.ble_eq.mp hl,(order_perm 24 _).nodup_iff.mp (Moment.ascending_nodup ha)⟩

theorem mem_tags {w : Wire} {z : ℕ} :
    z ∈ tags h M l w ↔ ∃ x ∈ M, w.tag h x.1 x.2 l = z := by
  rw [tags,List.mem_eraseDups,List.mem_map]

theorem tag_apart (hs : Scan h n M l rows = true) (i j : Fin rows.length)
    {z : ℕ} (hi : z ∈ tags h M l (rows.get i)) (hj : z ∈ tags h M l (rows.get j)) : i = j := by
  have hh := List.pairwise_iff_get.mp (List.nodup_flatMap.mp (scanned hs).2).2
  rcases lt_trichotomy i j with ht|ht|ht
  · exact ((hh i j ht) hi hj).elim
  · exact ht
  · exact ((hh j i ht) hj hi).elim

theorem images (h : ℕ) (rows : List Wire) (M : List PQ) (l : Rays)
    (t : Fin (rows.flatMap (tags h M l)).length) :
    ∃ (i : Fin rows.length) (x : PQ), x ∈ M ∧ (rows.get i).tag h x.1 x.2 l =
      (rows.flatMap (tags h M l)).get t := by
  obtain ⟨w,hw,hz⟩ := List.mem_flatMap.mp ((rows.flatMap (tags h M l)).get_mem t)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
  exact ⟨i,mem_tags.mp hz⟩

theorem lower_scan {m : ℕ} {a : Fin m → Frame d e h k} (u : Fin rows.length → Datum d e h)
    (hf : ∀ i, (rows.get i).Fits (u i).S (u i).B) (ht : ∀ i, (u i).s = s)
    (act : Action s M) (hs : Scan h (grass n h) M l rows = true)
    (hd : Module.finrank F (solveSpace s) ≤ n) (ha : Assembly a u) :
    Orb.Over a s ∧ Separate a := by
  have hall (i : Fin rows.length) (x : PQ) (hx : x ∈ M) :=
    tag_eq (a := low (u i)) (hf i) (act.valid x hx).p (act.valid x hx).q l
  constructor
  · choose i x hx hm using images h rows M l
    have hg (j) (y) : pick e (x j).2 (quad s y) = quad (u (i j)).s (pick d (x j).1 y) := by
      rw [ht]
      exact (act.valid _ (hx j)).quad_eq y
    choose V Z hz using fun j => lift_parent s (u (i j)) _ _ (hg j)
    have he (j) : mark (low (datum (V j))) 1 1 l = (rows.flatMap (tags h M l)).get j :=
      (low_mark (hz j) l).trans ((hall _ _ (hx j)).trans (hm j))
    have hi : Function.Injective V := by
      intro j t hj
      apply (scanned hs).2.get_inj_iff.mp
      rw [← he,← he,hj]
    intro W
    have hh : Nat.card (Planes s h) ≤ Nat.card (Fin (rows.flatMap (tags h M l)).length) := by
      rw [planes_card s h (datum W).solve_bound,Nat.card_fin]
      exact (grass_mono hd h).trans (scanned hs).1
    obtain ⟨j,rfl⟩ := saturate _ hi hh W
    exact (ha.above _).transport (hz j)
  · apply ha.separate
    rintro i j P ⟨Q,Z,hg⟩
    obtain ⟨x,hx,hq,hg',_⟩ := act.matches (ht i) (ht j) hg
    obtain ⟨y,hy,hj,hi,_⟩ := act.matches (P := 1) (Q := 1) (Z := 1) (ht i) (ht i)
      (Datum.Admits.refl _)
    apply tag_apart hs i j (mem_tags.mpr ⟨y,hy,rfl⟩)
    exact mem_tags.mpr ⟨x,hx,((tag_eq (a := low (u j)) (hf j) (act.valid _ hx).p hq l).symm.trans
      (low_mark hg' l).symm).trans ((low_mark hi l).trans
        (tag_eq (a := low (u i)) (hf i) (act.valid _ hy).p hj l))⟩

#print axioms lower_scan

end Gruppen2048.Binary.Fourth.Layer.Root
