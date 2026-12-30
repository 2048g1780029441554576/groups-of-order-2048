module

public import Gruppen2048.PcLayerCode
public import Gruppen2048.PcLayerPalette
public import Gruppen2048.PcMarkWords

/-!
# Verzweigung mit beliebig breiter letzter Schicht

Jede Zeile enthält einen konkreten Code für eine gewählte Maskenbasis.
Die Zeilen dürfen mehrere Vertreter desselben Isomorphietyps enthalten.
-/

@[expose] public section

namespace Gruppen2048.PC

structure LayerRow (test : Code → ℕ → Bool) (k : ℕ) (rs : Code)
    (bs : List ℕ) (ss : Code) : Prop where
  length : bs.length = k
  normal : ∀ a ∈ (combos bs).tail, a ∈ normalBits rs
  grows : (combos bs).tail.all (test rs) = true
  shows : ShowsLines rs ss bs
  bound : Bounded ss
  size : ss.length = rs.length + k
  proj : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true

variable {p : List ℕ} {test : Code → ℕ → Bool} {rs ss : Code} {k : ℕ}
  {bs : List ℕ} {H G : Type} [Group H] [Group G] {xs : List H}

theorem LayerRow.normal_get (h : LayerRow test k rs bs ss) (i : Fin bs.length) :
    bs.get i ∈ normalBits rs := by
  apply h.normal
  rw [← maskLines_get]
  exact maskLines_basis_mem bs.get i

theorem LayerRow.sound (h : LayerRow test k rs bs ss) (hp : Presents rs xs)
    (hh : HasShape H p) (hpos : 0 < p.length) (hr : Ready p test rs) :
    ∃ (K : Type) (_ : Group K), HasShape K (p ++ [k]) ∧ HasCode K ss := by
  rw [← h.length]
  exact ShowsLines.sound (ShowsLines.of_list h.shows) hp hh hpos hr h.normal_get
    (by rw [maskLines_get]; exact h.grows)

theorem LayerRow.cover (h : LayerRow test k rs bs ss) (hp : Presents rs xs)
    (hh : HasShape H p) (hpos : 0 < p.length) (hr : Ready p test rs)
    {φ : G →* H} {d : Fin k → ℕ} (hd : MaskModel φ rs xs d)
    (hn : ∀ i, d i ∈ normalBits rs) (hs : ∀ y ∈ bs, y ∈ maskLines d) :
    HasCode G ss := by
  have he := h.length
  subst k
  have hz : 0 ∉ (combos bs).tail := fun h0 => Bool.false_ne_true
    ((test_zero hp hh hr hpos).symm.trans (List.all_eq_true.mp h.grows 0 h0))
  apply ShowsLines.cover (ShowsLines.of_list h.shows) hp hh hpos hr h.normal_get _ hd hn
  · rw [maskLines_get]
    exact tail_combos_subset hs hz
  · rw [maskLines_get]
    exact h.grows

inductive LayerRows (test : Code → ℕ → Bool) (k : ℕ) (rs : Code) :
    List (List ℕ) → List Code → Prop
  | nil : LayerRows test k rs [] []
  | cons {bs ss rows cs} : LayerRow test k rs bs ss → LayerRows test k rs rows cs →
      LayerRows test k rs (bs :: rows) (ss :: cs)

variable {rows : List (List ℕ)} {cs : List Code}

theorem LayerRows.forward (h : LayerRows test k rs rows cs) (hm : bs ∈ rows) :
    ∃ ss ∈ cs, LayerRow test k rs bs ss := by
  induction h with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨s,hs,hr⟩ := ih hm
    exact ⟨s,List.mem_cons_of_mem _ hs,hr⟩

theorem LayerRows.backward (h : LayerRows test k rs rows cs) (hm : ss ∈ cs) :
    ∃ bs ∈ rows, LayerRow test k rs bs ss := by
  induction h with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨s,hs,hr⟩ := ih hm
    exact ⟨s,List.mem_cons_of_mem _ hs,hr⟩

structure LayerBranch (test : Code → ℕ → Bool) (k : ℕ) (rs : Code) (cs : List Code) : Prop where
  verified : ∃ c : Palette, c.check k (viable rs test) = true ∧
    LayerRows test k rs (c.choices k (viable rs test)) cs

theorem LayerBranch.cover (h : LayerBranch test k rs cs) [Finite G]
    (hg : HasShape G (p ++ [k])) (hpos : 0 < p.length) (hr : Ready p test rs)
    (hcode : HasCode (G ⧸ series G p.length) rs) :
    ∃ ss ∈ cs, HasCode G ss := by
  obtain ⟨xs,hp⟩ := hcode
  let φ := QuotientGroup.mk' (series G p.length)
  have hk : Nat.card φ.ker = 2^k := by
    rw [show φ.ker = series G p.length from QuotientGroup.ker_mk' _]
    exact hg.last_layer.1
  obtain ⟨d,hn,_,K,_,_,ψ,e,_,hd⟩ := hg.realized_masks hg.layer_parent φ
    (QuotientGroup.mk'_surjective _) hk hp hr
  obtain ⟨c,hc,hrows⟩ := h.verified
  obtain ⟨bs,hm,hs⟩ := hd.selection hp hg.layer_parent hpos hr hn (hg.iso e) hc
  obtain ⟨s,hmem,hrw⟩ := hrows.forward hm
  exact ⟨s,hmem,(hrw.cover hp hg.layer_parent hpos hr hd hn hs).iso e.symm⟩

inductive LayerChecked (test : Code → ℕ → Bool) (k : ℕ) : List Code → List Code → Prop
  | nil : LayerChecked test k [] []
  | cons {rs cs ys ds} : LayerBranch test k rs ys → LayerChecked test k cs ds →
      LayerChecked test k (rs :: cs) (ys ++ ds)

variable {ds : List Code}

theorem LayerChecked.forward (h : LayerChecked test k cs ds) (hm : rs ∈ cs) :
    ∃ ys, LayerBranch test k rs ys ∧ ∀ s ∈ ys, s ∈ ds := by
  induction h with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_,r,fun _ hs => List.mem_append_left _ hs⟩
    obtain ⟨s,hs,hr⟩ := ih hm
    exact ⟨s,hs,fun _ ht => List.mem_append_right _ (hr _ ht)⟩

theorem LayerChecked.backward (h : LayerChecked test k cs ds) (hm : ss ∈ ds) :
    ∃ rs ∈ cs, ∃ bs, LayerRow test k rs bs ss := by
  induction h with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,_,rows⟩ := r.verified
      obtain ⟨bs,_,hr⟩ := rows.backward hm
      exact ⟨_,List.mem_cons_self,bs,hr⟩
    obtain ⟨s,hs,hr⟩ := ih hm
    exact ⟨s,List.mem_cons_of_mem _ hs,hr⟩

theorem Stage.layer_cover (h : Stage p test cs) (hpos : 0 < p.length)
    (hc : LayerChecked test k cs ds) : Exhausts (p ++ [k]) ds := by
  intro G _ _ hg
  obtain ⟨rs,hr,hp⟩ := h.cover _ hg.layer_parent
  obtain ⟨ys,hb,hs⟩ := hc.forward hr
  obtain ⟨ss,hm,hq⟩ := hb.cover hg hpos (h.ready _ hr) hp
  exact ⟨ss,hs ss hm,hq⟩

end Gruppen2048.PC
