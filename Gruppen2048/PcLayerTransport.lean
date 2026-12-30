module

public import Gruppen2048.PcLayerMarkProject
public import Gruppen2048.PcLayerShifts
public import Gruppen2048.PcMarkOrbit
public import Gruppen2048.PcMarkQuick

/-!
# Transport eines Erzeugerwechsels über eine ganze letzte Schicht

Die Bahntabelle enthält Wörter in den Erzeugern der Elterngruppe. Jeder
Schritt ihrer Wege ist die Projektion eines geprüften Automorphismus der
Erweiterung. So lassen sich Wechsel der Elternerzeuger nach oben übertragen,
wobei am Ende nur die Substitution eines Bahnpunkts übrig bleibt.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Bilder der ersten n Erzeuger nach Projektion auf die Elterngruppe. -/
def low (n : ℕ) (g : Images) : Images := (g.take n).map (· % 2^n)

/-- In der Bahntabelle werden nur die projizierten Bilder benutzt. -/
def down (n : ℕ) (a : Change) : Change := ⟨low n a.img, []⟩

/-- Geprüfte Automorphismen und die zusätzlichen Verschiebungen im Kern. -/
def layerMoves (n k : ℕ) (autos : List Change) : Moves :=
  autos.map Change.img ++ layerShifts n k

variable {G H : Type} [Group G] [Group H] {rs ss : Code} {xs : List G}
  {ys : List H} {gs : Moves} {k : ℕ} {o : Orbit} {autos : List Change}

/-- Einen Weg in der Elterngruppe schrittweise in der Erweiterung ausführen. -/
theorem layer_path (π : G →* H)
    (hproj : ∀ {ws : List G}, Presents ss ws → Presents rs ((ws.take rs.length).map π) ∧
      (ws.drop rs.length).map π = List.replicate k 1)
    (hb : Bounded ss) (h0 : Presents ss xs)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (is : List ℕ) (t : Images) :
    ∃ us : List G, Presents ss us ∧ Reach (layerMoves rs.length k autos) xs us ∧
      substW ((xs.take rs.length).map π) (path rs (autos.map (down rs.length)) is t) =
        substW ((us.take rs.length).map π) t := by
  induction is generalizing xs with
  | nil =>
    refine ⟨xs,h0,.refl,?_⟩
    rw [path,substW,List.map_map]
    exact List.map_congr_left (fun i _ => (hproj h0).1.rels.word_mod_code i)
  | cons i is ih =>
    rw [path]
    cases he : (autos.map (down rs.length))[i]? with
    | none => exact ih h0
    | some a =>
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
      obtain ⟨hm,hc⟩ := quickMap_sound ⟨G,_,xs,h0⟩ hb (List.all_eq_true.mp ha g hg)
      have hu := presents_substW h0 rfl hm hc
      have hmove : Reach (layerMoves rs.length k autos) xs (substW xs g.img) :=
        .single (List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
      have hdown : ((substW xs g.img).take rs.length).map π =
          substW ((xs.take rs.length).map π) (down rs.length g).img := by
        change ((g.img.map (word xs)).take rs.length).map π = _
        rw [← List.map_take]
        exact substW_layer_drop π (hproj h0) (g.img.take rs.length)
      obtain ⟨us,hp,hr,heq⟩ := ih hu
      refine ⟨us,hp,hmove.trans hr,?_⟩
      simp only [← substW_comp (hproj h0).1.rels, ← hdown]
      exact heq

theorem layer_transport (π : G →* H)
    (hproj : ∀ {ws : List G}, Presents ss ws → Presents rs ((ws.take rs.length).map π) ∧
      (ws.drop rs.length).map π = List.replicate k 1)
    (hb : Bounded ss) (h0 : Presents ss xs)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (ho : o.autos = autos.map (down rs.length))
    (hi : ∃ s ∈ o.points, s.img = ident rs.length)
    (ht : ∀ s ∈ o.points, ∃ es, o.edges rs s gs es = true)
    (hr : Reach gs ((xs.take rs.length).map π) ys) :
    ∃ s ∈ o.points, ∃ us : List G, Presents ss us ∧ Reach (layerMoves rs.length k autos) xs us ∧
      ys = substW ((us.take rs.length).map π) s.img := by
  induction hr with
  | refl =>
    obtain ⟨s,hs,he⟩ := hi
    exact ⟨s,hs,xs,h0,.refl,by rw [he,substW_ident (hproj h0).1.rels]⟩
  | @step as g _ hg ih =>
    obtain ⟨s,hs,us,hu,hr,rfl⟩ := ih
    obtain ⟨es,he⟩ := ht s hs
    obtain ⟨t,ht',is,heq⟩ := Orbit.edges_sound he hg
    obtain ⟨vs,hv,hr',hp⟩ := layer_path π hproj hb hu ha is t.img
    exact ⟨t,ht',vs,hv,hr.trans hr',by rw [substW_comp (hproj hu).1.rels,heq,ho,hp]⟩

end Gruppen2048.PC.Mark
