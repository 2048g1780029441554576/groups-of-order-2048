module

public import Gruppen2048.PcLayerMany
public import Gruppen2048.PcLayerAligned

/-!
# Schichten mit vorgegebener Erreichbarkeit in der Elterngruppe

Statt einer Bahntabelle wird nur vorausgesetzt, dass zwei Markierungen der
Elterngruppe mit denselben zulässigen Geraden durch projizierte Automorphismen
verbunden sind. Ein solcher Weg lässt sich schrittweise in die Erweiterung
heben. Der verbleibende Unterschied liegt im Kern der Projektion und wird
durch die Verschiebungen der letzten Schicht ausgeglichen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Ein Weg aus projizierten Automorphismen in der Elterngruppe wird zu einem
Weg aus den Automorphismen selbst in der Erweiterung gehoben. -/
theorem reach_layer_lift {G H : Type} [Group G] [Group H] {rs ss : Code}
    {xs : List G} {ys : List H} {k : ℕ} {autos : List Change} (π : G →* H)
    (hproj : ∀ {ws : List G}, Presents ss ws → Presents rs ((ws.take rs.length).map π) ∧
      (ws.drop rs.length).map π = List.replicate k 1)
    (hb : Bounded ss) (h0 : Presents ss xs)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (hr : Reach ((autos.map (down rs.length)).map Change.img)
      ((xs.take rs.length).map π) ys) :
    ∃ us : List G, Presents ss us ∧ Reach (autos.map Change.img) xs us ∧
      (us.take rs.length).map π = ys := by
  induction hr with
  | refl => exact ⟨xs,h0,.refl,rfl⟩
  | @step as g _ hg ih =>
    obtain ⟨us,hu,hru,rfl⟩ := ih
    obtain ⟨b,hbm,rfl⟩ := List.mem_map.mp hg
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hbm
    -- Der geprüfte Automorphismus erhält die Relationen der Erweiterung.
    obtain ⟨hm,hc⟩ := quickMap_sound ⟨G,_,us,hu⟩ hb (List.all_eq_true.mp ha a ham)
    have hu' := presents_substW hu rfl hm hc
    refine ⟨substW us a.img,hu',.step hru (List.mem_map.mpr ⟨a,ham,rfl⟩),?_⟩
    -- Nach der Projektion bleibt genau der Schritt in der Elterngruppe.
    change ((a.img.map (word us)).take rs.length).map π = _
    rw [← List.map_take]
    exact substW_layer_drop π (hproj hu) (a.img.take rs.length)

variable {rs ss : Code} {p : List ℕ} {k : ℕ} {gs : Moves}
  {t : Code → ℕ → Bool} {autos : List Change} {bs : List ℕ} {ps : List (ℕ × List ℕ)}

/-- Eine Schicht ist markiert, sobald die projizierten Automorphismen je zwei
Markierungen der Elterngruppe mit den vorgegebenen Geraden verbinden. -/
theorem Marked.layerReach {d : ℕ} {es : Code} (h : Marked (d::p) rs gs)
    (hr : Ready (d::p) t rs)
    (hrow : LayerRow t k rs bs ss) (hshow : showCheck rs ss bs ps = true)
    (helem : ∃ (E : Type) (_ : Group E) (us : List E), Presents es us ∧ HasShape E [d])
    (hfirst : isMap ss es (ident d ++ List.replicate (ss.length-d) 0) = true)
    (hn : d ≤ rs.length)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (hlift : ∀ {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H},
      Presents rs xs → Presents rs ys →
      (∀ v ∈ viable rs t, HasLine φ rs xs v ↔ v ∈ (combos bs).tail) →
      (∀ v ∈ viable rs t, HasLine φ rs ys v ↔ v ∈ (combos bs).tail) →
      Reach ((autos.map (down rs.length)).map Change.img) xs ys) :
    Marked ((d::p) ++ [k]) ss (layerMovesMany d rs.length k autos) := by
  have hpos : 0 < (d::p).length := by simp
  obtain ⟨H,_,hh,ws,hp⟩ := h.sound
  have hs := hrow.sound hp hh hpos hr
  refine ⟨hrow.bound,hs,?_⟩
  intro G _ xs ys hx hy
  have : Finite G := hx.finite
  obtain ⟨K,_,hk,hcode⟩ := hs
  obtain ⟨e⟩ := hcode.equiv (show HasCode G ss from ⟨xs,hx⟩)
  have hg := hk.iso e
  obtain ⟨π,hπ,hkπ,_,_⟩ := hp.layer_projection hx hrow.size hrow.proj
  have hproj {zs : List G} (hz : Presents ss zs) :
      Presents rs ((zs.take rs.length).map π) ∧ (zs.drop rs.length).map π = List.replicate k 1 :=
    hp.layer_mark hz hrow.size hrow.proj hg hh π hπ hkπ
  have hsplit {zs : List G} (hz : Presents ss zs) :
      zs.map π = (zs.take rs.length).map π ++ List.replicate k 1 := by
    rw [← (hproj hz).2,← List.map_append,List.take_append_drop]
  -- Die vorgegebenen Geraden sind duplikatfrei und schöpfen die Schranke aus.
  have hzero : 0 ∉ (combos bs).tail := fun h0 => Bool.false_ne_true
    ((test_zero hp hh hr hpos).symm.trans (List.all_eq_true.mp hrow.grows 0 h0))
  have hlen : (combos bs).tail.length + 1 = 2 ^ k := by
    rw [← maskLines_get,maskLines_length,hrow.length]
  -- Jede Markierung der Erweiterung sieht in der Elterngruppe dieselben Geraden.
  have hlines {zs : List G} (hz : Presents ss zs) :
      ∀ v ∈ viable rs t,
        HasLine π rs ((zs.take rs.length).map π) v ↔ v ∈ (combos bs).tail := by
    have hm := showCheck_aligned (hproj hz).1 hz hr.1 hshow π
      (by rw [hrow.length]; exact hsplit hz)
    intro v hv
    have hv' : v ∈ normalBits rs ∧ t rs v = true := by simpa [viable] using hv
    exact ⟨layer_line_exhaust hg hh hpos hπ hkπ (hproj hz).1 hr
      ((combos_nodup_iff _).mpr hzero).tail
      (fun a hat => ⟨hrow.normal _ hat,List.all_eq_true.mp hrow.grows a hat,hm a hat⟩)
      hlen v hv'.1 hv'.2,hm v⟩
  obtain ⟨us,hu,hrch,he⟩ := reach_layer_lift π hproj hrow.bound hx ha
    (hlift (hproj hx).1 (hproj hy).1 (hlines hx) (hlines hy))
  have hreach : Reach (layerMovesMany d rs.length k autos) xs us :=
    hrch.mono (fun _ hm => List.mem_append_left _ hm)
  -- Der Rest liegt im Kern und wird durch Verschiebungen ausgeglichen.
  exact hreach.trans ((reach_layer_kernelMany hp hh hg hu hy hn hrow.size hrow.proj helem hfirst
    π hπ hkπ he).mono (fun _ hm => List.mem_append_right _ hm))

end Gruppen2048.PC.Mark
