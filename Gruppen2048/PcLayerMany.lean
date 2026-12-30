module

public import Gruppen2048.PcLayerStabilizer
public import Gruppen2048.PcLayerKernelMany
public import Gruppen2048.PcBasisKey

/-! Erzeugerwechsel für Schichten über beliebigem Erzeugerrang ab zwei. -/

@[expose] public section

namespace Gruppen2048.PC

theorem BasisCover.fullSpace {vs bs : List ℕ} {k : ℕ} (h : vs.length + 1 = 2 ^ k)
    (hb : ∀ a ∈ bs, a ∈ vs) : BasisCover k vs [bs] := by
  intro b hz hv
  have he := maskLines_length b
  have hp := perm_of_nodup_of_subset (maskLines_nodup hz) hv (by omega)
  exact ⟨bs,List.mem_singleton_self _,fun a ha => hp.mem_iff.mpr (hb _ ha)⟩

namespace Mark

def layerMovesMany (d n k : ℕ) (autos : List Change) : Moves :=
  autos.map Change.img ++ layerShiftsMany d n k

variable {rs ss : Code} {p : List ℕ} {k : ℕ} {gs : Moves} {o : Orbit}
  {t : Code → ℕ → Bool} {autos : List Change} {vs bs : List ℕ} {ps : List (ℕ × List ℕ)}

theorem Marked.layerMany {d : ℕ} {es : Code} (h : Marked (d::p) rs gs) (hr : Ready (d::p) t rs)
    (hrow : LayerRow t k rs bs ss) (hshow : showCheck rs ss bs ps = true)
    (helem : ∃ (E : Type) (_ : Group E) (us : List E), Presents es us ∧ HasShape E [d])
    (hfirst : isMap ss es (ident d ++ List.replicate (ss.length-d) 0) = true)
    (hn : d ≤ rs.length)
    (hsub : layerShifts rs.length k ⊆ layerShiftsMany d rs.length k)
    (ha : autos.all (fun a => quickMap ss ss a.img a.pre) = true)
    (ho : o.autos = autos.map (down rs.length))
    (hv : viable rs t = vs) (hc : o.layerCheck rs ss k gs vs bs = true) :
    Marked ((d::p) ++ [k]) ss (layerMovesMany d rs.length k autos) := by
  subst vs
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
  simp only [Orbit.layerCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq] at hc
  have htable (s : Point) (hs : s ∈ o.points) :
      s.escape rs ss k (viable rs t) bs = true ∧ ∃ es, o.edges rs s gs es = true := by
    obtain ⟨⟨a,es⟩,hm,rfl⟩ := List.mem_map.mp hs
    exact ⟨(hc.2 _ hm).1,es,(hc.2 _ hm).2⟩
  obtain ⟨s,hs,us,hu,hrch,he⟩ :=
    layer_transport π hproj hrow.bound hx ha ho hc.1 (fun s hm => (htable s hm).2)
      (h.full (hproj hx).1 (hproj hy).1)
  have hsplit {zs : List G} (hz : Presents ss zs) :
      zs.map π = (zs.take rs.length).map π ++ List.replicate k 1 := by
    rw [← (hproj hz).2,← List.map_append,List.take_append_drop]
  have hid : s.img = ident rs.length := by
    by_contra hne
    have hnew := (hproj hy).1
    rw [he] at hnew
    obtain ⟨hn',ht,hnot,hex⟩ := Point.extra (hproj hu).1 hu hr.1 π (hsplit hu)
      hnew (htable s hs).1 hne
    rw [← he] at hex
    have hz : 0 ∉ (combos bs).tail := fun h0 => Bool.false_ne_true
      ((test_zero hp hh hr hpos).symm.trans (List.all_eq_true.mp hrow.grows 0 h0))
    have hlen : (combos bs).tail.length + 1 = 2 ^ k := by
      rw [← maskLines_get,maskLines_length,hrow.length]
    have hm := showCheck_aligned (hproj hy).1 hy hr.1 hshow π
      (by rw [hrow.length]; exact hsplit hy)
    exact hnot (layer_line_exhaust hg hh hpos hπ hkπ (hproj hy).1 hr
      ((combos_nodup_iff _).mpr hz).tail
      (fun a ha => ⟨hrow.normal _ ha,List.all_eq_true.mp hrow.grows a ha,hm a ha⟩)
      hlen _ hn' ht hex)
  rw [hid,substW_ident (hproj hu).1.rels] at he
  have hreach : Reach (layerMovesMany d rs.length k autos) xs us := by
    apply hrch.mono
    intro g hm
    exact List.mem_append.mpr ((List.mem_append.mp hm).imp_right (fun h => hsub h))
  exact hreach.trans ((reach_layer_kernelMany hp hh hg hu hy hn hrow.size hrow.proj helem hfirst
    π hπ hkπ he.symm).mono (fun _ hm => List.mem_append_right _ hm))

end Mark

end Gruppen2048.PC
