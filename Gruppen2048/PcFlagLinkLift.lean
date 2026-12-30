module

public import Gruppen2048.PcFlagLink

/-!
# Heben einer Verbindung zweier Markierungen in die nächste Schicht

Eine Verbindung im Sinne von `Link` setzt voraus, dass jede duplikatfreie Liste
zulässiger Geraden der richtigen Länge bereits alle Geraden enthält. Für die
Projektion einer Schicht auf ihre Elterngruppe folgt dies aus der Schranke für
die eindimensionalen Faktoren. Damit lässt sich eine umgekehrt gerichtete
Verbindung in der Elterngruppe zur Markierung der ganzen Schicht heben.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

/-- Eine umgekehrt gerichtete Verbindung liefert den Weg von der zweiten zur
ersten Markierung. -/
theorem Link.reach_of_rev {rs : Code} {vs ps : List ℕ} {f g : Images} {hs ls : Moves}
    (hlink : Link rs vs ps f g hs ls true)
    {G H : Type} [Group G] [Group H] {φ : G →* H} {xs ys : List H}
    (hx : Presents rs xs) (hy : Presents rs ys) (he : Exhausts rs φ vs ps.length)
    (hex : Exact rs φ xs vs ps) (hey : Exact rs φ ys vs ps)
    (hr : Reach hs (substW xs f) (substW ys g)) : Reach ls ys xs := by
  have hm := hlink hx hy he hex hey hr
  first
    | exact hm
    | simpa only [if_true] using hm
    | simpa using hm

/-- Für die Projektion einer Schicht der Breite `k` schöpft jede duplikatfreie
Liste aus `2^k - 1` zulässigen Geraden alle zulässigen Geraden aus, und zwar
für jede Markierung der Elterngruppe. -/
theorem exhausts_of_ready {G H : Type} [Group G] [Finite G] [Group H] {p : List ℕ}
    {k n : ℕ} {rs : Code} {t : Code → ℕ → Bool} {φ : G →* H} {vs : List ℕ}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (hpos : 0 < p.length)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hr : Ready p t rs) (hv : viable rs t = vs) (hn : n + 1 = 2^k) :
    Exhausts rs φ vs n := by
  -- Zulässigkeit bedeutet Normalität und Bestehen des Tests.
  have key : ∀ a ∈ vs, a ∈ normalBits rs ∧ t rs a = true := by
    intro a ha
    rw [← hv] at ha
    simpa [viable] using ha
  intro xs hx ps hnd hlen hps v hvs
  constructor
  · intro hl
    exact layer_line_exhaust hg hh hpos hφ hk hx hr hnd
      (fun a ha => ⟨(key a (hps a ha).1).1,(key a (hps a ha).1).2,(hps a ha).2⟩)
      (by rw [hlen]; exact hn) v (key v hvs).1 (key v hvs).2 hl
  · intro hm
    exact (hps v hm).2

end Gruppen2048.PC.Mark.Flag

namespace Gruppen2048.PC.Mark

open Flag

variable {rs ss : Code} {p : List ℕ} {k : ℕ} {gs : Moves}
  {t : Code → ℕ → Bool} {autos : List Change} {bs : List ℕ}
  {qs : List (ℕ × List ℕ)} {vs ps : List ℕ}

/-- Eine Schicht ist markiert, sobald die Züge der Elterngruppe durch eine
umgekehrt gerichtete Verbindung auf die projizierten Automorphismen
zurückgeführt sind. -/
theorem Marked.layerLink {d : ℕ} {es : Code} (h : Marked (d::p) rs gs)
    (hr : Ready (d::p) t rs)
    (hrow : LayerRow t k rs bs ss) (hshow : showCheck rs ss bs qs = true)
    (helem : ∃ (E : Type) (_ : Group E) (us : List E), Presents es us ∧ HasShape E [d])
    (hfirst : isMap ss es (ident d ++ List.replicate (ss.length-d) 0) = true)
    (hn : d ≤ rs.length)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (hv : viable rs t = vs) (hp : (combos bs).tail = ps)
    (hlink : Link rs vs ps (ident rs.length) (ident rs.length) gs
      ((autos.map (down rs.length)).map Change.img) true) :
    Marked ((d::p) ++ [k]) ss (layerMovesMany d rs.length k autos) := by
  have hpos : 0 < (d::p).length := by simp
  obtain ⟨H,_,hh,ws,hw⟩ := h.sound
  have hs := hrow.sound hw hh hpos hr
  refine ⟨hrow.bound,hs,?_⟩
  intro G _ xs ys hx hy
  have : Finite G := hx.finite
  obtain ⟨K,_,hk,hcode⟩ := hs
  obtain ⟨e⟩ := hcode.equiv (show HasCode G ss from ⟨xs,hx⟩)
  have hg := hk.iso e
  obtain ⟨π,hπ,hkπ,_,_⟩ := hw.layer_projection hx hrow.size hrow.proj
  have hproj {zs : List G} (hz : Presents ss zs) :
      Presents rs ((zs.take rs.length).map π) ∧ (zs.drop rs.length).map π = List.replicate k 1 :=
    hw.layer_mark hz hrow.size hrow.proj hg hh π hπ hkπ
  have hsplit {zs : List G} (hz : Presents ss zs) :
      zs.map π = (zs.take rs.length).map π ++ List.replicate k 1 := by
    rw [← (hproj hz).2,← List.map_append,List.take_append_drop]
  -- Die vorgegebenen Geraden sind duplikatfrei und erreichen die Schranke.
  have hzero : 0 ∉ (combos bs).tail := fun h0 => Bool.false_ne_true
    ((test_zero hw hh hr hpos).symm.trans (List.all_eq_true.mp hrow.grows 0 h0))
  have hlen : (combos bs).tail.length + 1 = 2 ^ k := by
    rw [← maskLines_get,maskLines_length,hrow.length]
  have hnd : ps.Nodup := by
    rw [← hp]
    exact ((combos_nodup_iff _).mpr hzero).tail
  -- Die Schranke gilt für jede Markierung der Elterngruppe.
  have hex : Flag.Exhausts rs π vs ps.length :=
    exhausts_of_ready hg hh hpos hπ hkπ hr hv (by rw [← hp]; exact hlen)
  -- Jede Markierung der Erweiterung sieht genau die vorgegebenen Geraden.
  have hexact {zs : List G} (hz : Presents ss zs) :
      Exact rs π ((zs.take rs.length).map π) vs ps := by
    have hm := showCheck_aligned (hproj hz).1 hz hr.1 hshow π
      (by rw [hrow.length]; exact hsplit hz)
    refine hex (hproj hz).1 ps hnd rfl ?_
    intro a hat
    rw [← hp] at hat
    have hmem : a ∈ viable rs t := by
      have hc : a ∈ normalBits rs ∧ t rs a = true :=
        ⟨hrow.normal _ hat,List.all_eq_true.mp hrow.grows a hat⟩
      simpa [viable] using hc
    exact ⟨hv ▸ hmem,hm a hat⟩
  -- Die Elterngruppe verbindet beide Markierungen, hier in umgekehrter Richtung.
  have hback : Reach gs (substW ((ys.take rs.length).map π) (ident rs.length))
      (substW ((xs.take rs.length).map π) (ident rs.length)) := by
    rw [substW_ident (hproj hy).1.rels,substW_ident (hproj hx).1.rels]
    exact h.full (hproj hy).1 (hproj hx).1
  have hup : Reach ((autos.map (down rs.length)).map Change.img)
      ((xs.take rs.length).map π) ((ys.take rs.length).map π) :=
    Link.reach_of_rev hlink (hproj hy).1 (hproj hx).1 hex (hexact hy) (hexact hx) hback
  -- Der Weg wird schrittweise in die Erweiterung gehoben.
  obtain ⟨us,hu,hrch,he⟩ := reach_layer_lift π hproj hrow.bound hx ha hup
  have hreach : Reach (layerMovesMany d rs.length k autos) xs us :=
    hrch.mono (fun _ hm => List.mem_append_left _ hm)
  -- Der Rest liegt im Kern und wird durch Verschiebungen ausgeglichen.
  exact hreach.trans ((reach_layer_kernelMany hw hh hg hu hy hn hrow.size hrow.proj helem hfirst
    π hπ hkπ he).mono (fun _ hm => List.mem_append_right _ hm))

end Gruppen2048.PC.Mark
