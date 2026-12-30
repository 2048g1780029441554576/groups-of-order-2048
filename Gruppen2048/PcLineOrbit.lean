module

public import Gruppen2048.PcLineActions
public import Gruppen2048.PcLayerJoin
public import Gruppen2048.PcLayerUnmarked
public import Gruppen2048.PcMarkStage

/-!
# Bahnen mehrdimensionaler letzter Schichten

Der Wechsel der Elternerzeuger wirkt gleichzeitig auf sämtliche
eindimensionalen Faktoren. Eine abgeschlossene Tabelle von Maskenmengen
schränkt daher die möglichen Isomorphismen der Erweiterungen ein.
Eine obere Schranke für die Bahn genügt für den Trennungsbeweis.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

abbrev Lines := List ℕ
abbrev LineTable := List (List (ℕ × ℕ))

/-- Alle Faktoren des neuen Punkts gehen aus Faktoren des alten hervor. -/
def carries (a : List (ℕ × ℕ)) (s t : Lines) : Bool :=
  t.all fun y => a.any fun p => p.2 == y && s.contains p.1

def trapped (vs : List ℕ) (as : LineTable) (ts : List Lines) (bs : List ℕ) : Bool :=
  ts.any (fun s => s.all ((combos bs).tail.contains ·)) &&
    ts.all fun s => s.all (vs.contains ·) &&
      as.all fun a => ts.any (carries a s)

variable {G H : Type} [Group G] [Group H] {rs : Code} {xs ys : List H} {gs : Moves}
  {φ : G →* H} {as : LineTable} {ts : List Lines} {bs vs : List ℕ}

theorem LineActions.propagate (h : LineActions rs gs as) (hb : Bounded rs)
    (ht : trapped vs as ts bs = true) (hd : Reach gs xs ys)
    (hs : ∀ a ∈ (combos bs).tail, HasLine φ rs xs a) :
    ∃ s ∈ ts, ∀ b ∈ s, b ∈ vs ∧ HasLine φ rs ys b := by
  simp only [trapped,carries,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq,List.contains_iff_mem] at ht
  induction hd with
  | refl =>
    obtain ⟨s,hm,hsub⟩ := ht.1
    exact ⟨s,hm,fun b h => ⟨(ht.2 _ hm).1 _ h,hs _ (hsub _ h)⟩⟩
  | step _ hg ih =>
    obtain ⟨s,hm,hline⟩ := ih
    obtain ⟨a,ha,hvalid⟩ := h.find hg
    obtain ⟨t,ht',hc⟩ := (ht.2 s hm).2 a ha
    refine ⟨t,ht',fun b hmem => ⟨(ht.2 t ht').1 b hmem,?_⟩⟩
    obtain ⟨p,hp,rfl,hp'⟩ := hc b hmem
    exact hvalid hb p hp (hline _ hp').2

variable {p : List ℕ} {k : ℕ} {test : Code → ℕ → Bool} {r s : Code} {ds : List ℕ}

def avoids (ts : List Lines) (ds : List ℕ) :=
  ts.all fun s => !(s.all ((combos ds).tail.contains ·))

theorem Marked.different (hm : Marked p rs gs) (hr : Ready p test rs)
    (hpos : 0 < p.length) (ha : LineActions rs gs as)
    (h₁ : LayerRow test k rs bs r) (h₂ : LayerRow test k rs ds s)
    (ht : trapped (viable rs test) as ts bs = true) (hn : avoids ts ds = true) :
    DistinctAt (p ++ [k]) r s := by
  intro G _ _ hg hc hd
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  obtain ⟨φ,hφ,hkφ,hb⟩ := h₁.factors hp hh hpos hr hc
  obtain ⟨χ,hχ,hkχ,hd'⟩ := h₂.factors hp hh hpos hr hd
  obtain ⟨ys,hy,he⟩ := (hg.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mp
    ⟨MulEquiv.refl G⟩
  obtain ⟨t,ht',hl⟩ := ha.propagate (φ := φ) hm.bound ht (hm.full hp hy) fun a h =>
    (hb a (h₁.normal _ h) (List.all_eq_true.mp h₁.grows _ h)).mpr h
  have hn' := List.all_eq_true.mp hn t ht'
  have hex : t.all ((combos ds).tail.contains ·) = true := by
    apply List.all_eq_true.mpr
    intro b h
    obtain ⟨hv,hline⟩ := hl b h
    obtain ⟨hnb,htb⟩ := List.mem_filter.mp hv
    exact List.contains_iff_mem.mpr ((hd' b hnb htb).mp ((he b hnb htb).mpr hline))
  rw [hex] at hn'
  contradiction

def separates (vs : List ℕ) (as : LineTable) : List (List Lines) → List (List ℕ) → Bool
  | [], [] => true
  | ts :: tss, bs :: bss =>
    trapped vs as ts bs && bss.all (avoids ts) && separates vs as tss bss
  | _, _ => false

theorem Marked.block (hm : Marked p rs gs) (hr : Ready p test rs)
    (hpos : 0 < p.length) (ha : LineActions rs gs as)
    {tss : List (List Lines)} {rows : List (List ℕ)} {cs : List Code}
    (hw : LayerRows test k rs rows cs) (hv : viable rs test = vs)
    (ht : separates vs as tss rows = true) : LayerBlock p k rs cs := by
  subst vs
  refine layerBlock_of_rows hm.sound hpos hr hw ?_
  induction hw generalizing tss with
  | nil => exact .nil
  | @cons bs r rows cs h₁ hw ih =>
    cases tss with
    | nil => contradiction
    | cons ts tss =>
      simp only [separates,Bool.and_eq_true,List.all_eq_true] at ht
      refine List.pairwise_cons.mpr ⟨?_,ih ht.2⟩
      intro s hs
      obtain ⟨ds,hd,h₂⟩ := hw.backward hs
      exact hm.different hr hpos ha h₁ h₂ ht.1.1 (ht.1.2 ds hd)

end Gruppen2048.PC.Mark
