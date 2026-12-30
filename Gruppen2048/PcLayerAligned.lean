module

public import Gruppen2048.PcShowCheck

/-!
# Eindimensionale Faktoren einer vorgegebenen Projektion

Die Prüfung der Bildwörter fixiert ihre Reste modulo der Elternordnung.
Damit ist die zusammengesetzte Abbildung auf jedem Erzeuger vorgegeben
und stimmt mit jeder Projektion überein, die dieselbe Markierung besitzt.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem showCheck_aligned {G H : Type} [Group G] [Group H] {rs ss : Code}
    {xs : List H} {ys : List G} {bs : List ℕ} {ps : List (ℕ × List ℕ)}
    (hp : Presents rs xs) (hq : Presents ss ys) (hb : Bounded rs)
    (h : showCheck rs ss bs ps = true) (π : G →* H)
    (hπ : ys.map π = xs ++ List.replicate bs.length 1) :
    ∀ a ∈ (combos bs).tail, HasLine π rs xs a := by
  intro a ha
  simp only [showCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨hn,⟨_,q⟩,_,⟨⟨_,hlt⟩,hmod⟩,hf⟩ := h.2 a ha
  obtain ⟨A,_,vs,hv⟩ := normal_sound hb hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := A) (rs := rs) (b := a) ⟨vs,hv⟩
  obtain ⟨ψ,_,hws,_,_,hker⟩ := hp.project hw hb (liftCode_ok rs a)
  have hz : ψ z = 1 := (hker z).mpr (Or.inr rfl)
  have hlt' : ∀ n ∈ q, n < 2 ^ (liftCode rs a).length := by
    rw [liftCode_length]
    exact hlt
  change checks (Quick.fast (liftCode rs a)) ss q = true at hf
  rw [checks_fast hw (liftCode_bounded hb a) ss q hlt'] at hf
  have hr := hw.rels.of_isMap hf
  let f := hq.lift hr
  have hmap : ys.map f = q.map (word (ws ++ [z])) := hq.map_lift hr
  have hbase : ys.map π = (q.map (· % 2 ^ rs.length)).map (word xs) := by
    rw [hmod,List.map_append,List.map_replicate,word_zero,
      show (Mark.ident rs.length).map (word xs) = xs from Mark.substW_ident hp.rels,hπ]
  have he : ψ.comp f = π := by
    apply hq.hom_ext_map
    have comp : ys.map (ψ.comp f) = (ys.map f).map ψ := by rw [List.map_map]; rfl
    rw [comp,hmap,hbase,List.map_map,List.map_map]
    apply List.map_congr_left
    intro n _
    change ψ (word (ws ++ [z]) n) = word xs (n % 2 ^ rs.length)
    rw [← word_map,List.map_append,hws,List.map_singleton,hz,Mark.word_snoc_one,
      hp.rels.word_mod_code]
  exact ⟨A,_,f,ψ,ws,z,fun x => DFunLike.congr_fun he x,hw,hws,hz⟩

end Gruppen2048.PC
