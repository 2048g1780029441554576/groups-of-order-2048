module

public import Gruppen2048.PcLayerAligned
public import Gruppen2048.PcLayerFactorBound
public import Gruppen2048.PcLayerMarkProject
public import Gruppen2048.PcMarkOrbit
public import Gruppen2048.PcMarkQuick

/-!
# Ausschluss eines anderen Bahnpunktes

Ein Punkt mit nichtidentischen Elternbildern liefert eine zusätzliche
Faktorisierung, die in der Ausgangsliste fehlt. Hätte der Punkt dieselbe
Markierung wie diese Liste, ergäbe das mehr eindimensionale Faktoren als
bei der vorgegebenen Kerndimension möglich sind.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def Point.escape (rs ss : Code) (k : ℕ) (vs bs : List ℕ) (s : Point) :=
  s.img == ident rs.length ||
  (vs.contains s.tag && !((combos bs).tail.contains s.tag) &&
    s.pre.all (fun a => decide (a < 2 ^ (rs.length + 1))) &&
    checks (Quick.fast (liftCode rs s.tag)) ss s.pre &&
    (compose rs s.img s.pre == ident rs.length ++ List.replicate k 0))

variable {G H : Type} [Group G] [Group H] {p : List ℕ} {t : Code → ℕ → Bool}
  {rs ss : Code} {xs : List H} {ys : List G} {k : ℕ} {bs : List ℕ} {s : Point}

theorem Point.extra (hp : Presents rs xs) (hq : Presents ss ys)
    (hb : Bounded rs) (π : G →* H) (hπ : ys.map π = xs ++ List.replicate k 1)
    (hat : Presents rs (substW xs s.img))
    (ht : s.escape rs ss k (viable rs t) bs = true) (hne : s.img ≠ ident rs.length) :
    s.tag ∈ normalBits rs ∧ t rs s.tag = true ∧ s.tag ∉ (combos bs).tail ∧
      HasLine π rs (substW xs s.img) s.tag := by
  simp only [escape,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,
    ← Bool.not_eq_true,viable,List.mem_filter] at ht
  obtain ⟨⟨⟨⟨⟨hn,hg⟩,hnot⟩,hl⟩,hf⟩,he⟩ := ht.resolve_left hne
  refine ⟨hn,hg,hnot,?_⟩
  obtain ⟨A,_,vs,hv⟩ := normal_sound hb hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := A) (rs := rs) (b := s.tag) ⟨vs,hv⟩
  have hlt : ∀ i ∈ s.pre, i < 2 ^ (liftCode rs s.tag).length := by
    simpa only [liftCode_length] using hl
  rw [checks_fast hw (liftCode_bounded hb s.tag) ss s.pre hlt] at hf
  have hr := hw.rels.of_isMap hf
  let f := hq.lift hr
  have hmap : ys.map f = s.pre.map (word (ws ++ [z])) := hq.map_lift hr
  obtain ⟨ψ,_,hws,_,_,hker⟩ := hat.project hw hb (liftCode_ok rs s.tag)
  have hz : ψ z = 1 := (hker z).mpr (Or.inr rfl)
  have heq : ψ.comp f = π := by
    apply hq.hom_ext_map
    have comp : ys.map (ψ.comp f) = (ys.map f).map ψ := by rw [List.map_map]; rfl
    rw [comp,hmap]
    change (substW (ws ++ [z]) s.pre).map ψ = _
    rw [substW_drop (ys := ws) ψ hz s.pre,hws,substW_comp hp.rels,he,hπ]
    rw [substW,List.map_append,List.map_replicate,word_zero,
      show (ident rs.length).map (word xs) = xs from substW_ident hp.rels]
  exact ⟨A,_,f,ψ,ws,z,fun x => DFunLike.congr_fun heq x,hw,hws,hz⟩

end Gruppen2048.PC.Mark
