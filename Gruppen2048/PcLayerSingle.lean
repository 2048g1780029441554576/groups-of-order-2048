module

public import Gruppen2048.PcLayerRows

/-!
# Eindimensionale Schichten

Eine zulässige Maske genügt als Zeuge für ihre eigene Schicht. Zur Prüfung
der Projektion liefert die Nullmaske eine Realisierung der Elternrelationen
mit eindeutigen Normalwörtern. Die Nullmaske existiert, sobald das homogene
System der Erweiterungsbits überhaupt eine Lösung hat.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension

variable {rs : Code} {v : ℕ}

private theorem zero_of_normal (hv : v ∈ normalBits rs) : 0 ∈ normalBits rs := by
  rw [normalBits, solutions, Tests.mem_sols] at hv ⊢
  exact ⟨Nat.two_pow_pos _, fun p hp => ⟨(hv.2.1 p hp).1, by simp⟩,
    fun i _ => Nat.zero_testBit i⟩

private theorem putImages_zero (n : ℕ) (as : List ℕ) :
    putImages n as 0 = as ++ [2 ^ n] := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [putImages, putWord, ih]

private theorem relations_zero {G : Type} [Group G] {ys : List G} {z : G}
    (hb : Bounded rs) (hr : Relations (liftCode rs 0) (ys ++ [z])) :
    Relations rs ys := by
  have hl : ys.length = rs.length := by simpa using hr.length
  induction rs generalizing ys with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hl
    subst ys
    trivial
  | cons r rs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [liftCode, List.cons_append, Relations, Nat.zero_shiftRight] at hr
      obtain ⟨ht,hq,hi⟩ := hr
      obtain ⟨hb',_,hsq,him⟩ := hb
      rw [← hl] at hsq him
      refine ⟨ih hb' ht hl,?_,?_⟩
      · exact hq.trans (append_word ys z r.sq hsq).1
      · simp only [putRow, Nat.zero_shiftRight, putImages_zero, List.map_append] at hi
        have h := (List.append_inj' hi (by simp)).1
        exact h.trans (List.map_congr_left fun a ha => (append_word ys z a (him _ ha)).1)

private theorem single_projection (hb : Bounded rs) (hv : v ∈ normalBits rs) :
    isMap (liftCode rs v) rs (Mark.ident rs.length ++ [0]) = true := by
  obtain ⟨G,_,ws,hw⟩ := normal_sound hb (zero_of_normal hv)
  obtain ⟨ys,z,hp⟩ := split_lift (G := G) (rs := rs) (b := 0) ⟨ws,hw⟩
  have hr := relations_zero hb hp.rels
  have hu : UniqueWords rs ys := by
    intro a b ha hb' he
    have hlt : 2 ^ rs.length < 2 ^ (liftCode rs 0).length := by
      rw [liftCode_length]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    apply hp.unique (ha.trans hlt) (hb'.trans hlt)
    rw [← hr.length] at ha hb'
    rw [(append_word ys z a ha).1, (append_word ys z b hb').1, he]
  have hlt : ∀ i ∈ Mark.ident rs.length ++ [0], i < 2 ^ rs.length := by
    rw [List.forall_mem_append]
    refine ⟨?_,by simp⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hj)
  apply hr.to_checks hu hb hlt
  rw [List.map_append, List.map_singleton, word_zero]
  change Relations _ (Mark.substW ys (Mark.ident rs.length) ++ [1])
  rw [Mark.substW_ident hr]
  exact (liftCode_ok rs v).relations_append_one hb ys hr

theorem layerRow_single {rs : Code} {t : Code → ℕ → Bool} {v : ℕ}
    (hb : Bounded rs) (hv : v ∈ viable rs t) : LayerRow t 1 rs [v] (liftCode rs v) := by
  obtain ⟨hn,ht⟩ := List.mem_filter.mp hv
  have hc : (combos [v]).tail = [v] := by simp [combos]
  refine ⟨rfl,?_,?_,?_,liftCode_bounded hb v,liftCode_length rs v,single_projection hb hn⟩
  · simpa only [hc,List.forall_mem_singleton] using hn
  · simp [hc,ht]
  · intro H _ xs hp
    obtain ⟨G,_,ws,hw⟩ := normal_sound hb hn
    obtain ⟨ys,z,hq⟩ := split_lift (G := G) (rs := rs) (b := v) ⟨ws,hw⟩
    obtain ⟨π,hπ,hm,hz,_,hk⟩ := hp.project hq hb (liftCode_ok rs v)
    refine ⟨G,_,hq.finite,π,⟨_,hq⟩,hπ,kernel_card π z hk hz,?_⟩
    rw [hc,List.forall_mem_singleton]
    exact ⟨G,_,MonoidHom.id G,π,ys,z,fun _ => rfl,hq,hm,(hk z).mpr (.inr rfl)⟩

theorem layerRows_single {rs : Code} {t : Code → ℕ → Bool} {vs : List ℕ}
    (hb : Bounded rs) (hv : ∀ v ∈ vs, v ∈ viable rs t) :
    LayerRows t 1 rs (vs.map (fun v => [v])) (vs.map (liftCode rs)) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    exact .cons (layerRow_single hb hv.1) (ih hv.2)

end Gruppen2048.PC
