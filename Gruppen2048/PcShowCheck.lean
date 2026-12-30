module

public import Gruppen2048.PcLayerCode
public import Gruppen2048.PcMarkQuick
public import Gruppen2048.PcSeparate

/-!
# Prüfung der Projektionen auf die eindimensionalen Faktoren

Die angegebenen Bilder der Erzeuger werden in den einzelnen Faktoren
geprüft. Durch Streichen des letzten Bits müssen sie alle dieselbe
Projektion zur Elterngruppe liefern. Diese trifft jeden Elternerzeuger.
Die Wortanzahlen bestimmen dann die Ordnung des Kerns.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Für jede nichtleere Kombination der Masken wird eine passende Liste
von Erzeugerbildern gesucht. Die Schranke an die Bilder erlaubt für diese
Prüfungen die beschleunigte Multiplikation. -/
def showCheck (rs ss : Code) (bs : List ℕ) (ps : List (ℕ × List ℕ)) : Bool :=
  let proj := Mark.ident rs.length ++ List.replicate bs.length 0
  within ss && ok ss && (ss.length == rs.length + bs.length) && isMap ss rs proj &&
    (combos bs).tail.all fun a =>
      (normalBits rs).contains a && ps.any fun p =>
        p.1 == a && p.2.all (fun n => decide (n < 2 ^ (rs.length + 1))) &&
        p.2.map (· % 2 ^ rs.length) == proj &&
        checks (Quick.fast (liftCode rs a)) ss p.2

variable {rs ss : Code} {bs : List ℕ} {ps : List (ℕ × List ℕ)}

private theorem showCheck_unpack (h : showCheck rs ss bs ps = true) :
    Bounded ss ∧ ok ss = true ∧ ss.length = rs.length + bs.length ∧
    isMap ss rs (Mark.ident rs.length ++ List.replicate bs.length 0) = true ∧
    ∀ a ∈ (combos bs).tail, a ∈ normalBits rs ∧ ∃ q : List ℕ,
      (∀ n ∈ q, n < 2 ^ (rs.length + 1)) ∧
      q.map (· % 2 ^ rs.length) = Mark.ident rs.length ++ List.replicate bs.length 0 ∧
      checks (Quick.fast (liftCode rs a)) ss q = true := by
  simp only [showCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,hok⟩,hlen⟩,hm⟩,hps⟩ := h
  refine ⟨(within_iff _).mp hw,hok,hlen,hm,?_⟩
  intro a ha
  obtain ⟨hn,p,_,⟨⟨_,hq⟩,hmod⟩,hf⟩ := hps a ha
  exact ⟨hn,p.2,hq,hmod,hf⟩

theorem showCheck_info (h : showCheck rs ss bs ps = true) :
    ss.length = rs.length + bs.length ∧
    isMap ss rs (Mark.ident rs.length ++ List.replicate bs.length 0) = true ∧
    Bounded ss ∧ ∀ a ∈ (combos bs).tail, a ∈ normalBits rs := by
  obtain ⟨hs,_,hlen,hm,hq⟩ := showCheck_unpack h
  exact ⟨hlen,hm,hs,fun a ha => (hq a ha).1⟩

variable {H G : Type} [Group H] [Group G] {xs : List H} {ys : List G}

private theorem show_projection (hp : Presents rs xs) (hq : Presents ss ys)
    {k : ℕ} (hlen : ss.length = rs.length + k)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true) :
    ∃ φ : G →* H, Function.Surjective φ ∧ Nat.card φ.ker = 2 ^ k ∧
      ys.map φ = (Mark.ident rs.length ++ List.replicate k 0).map (word xs) := by
  have hr := hp.rels.of_isMap hm
  let φ := hq.lift hr
  have he : ys.map φ = _ := hq.map_lift hr
  have hs : Function.Surjective φ := by
    apply hp.surjective_of_gens
    intro x hx
    have hi : (Mark.ident rs.length).map (word xs) = xs := Mark.substW_ident hp.rels
    have hx' : x ∈ ys.map φ := by
      rw [he,List.map_append,hi]
      exact List.mem_append.mpr (Or.inl hx)
    obtain ⟨g,_,hg⟩ := List.mem_map.mp hx'
    exact ⟨g,hg⟩
  refine ⟨φ,hs,?_,he⟩
  have hc := φ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv,
    hp.card,hq.card,hlen,pow_add] at hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hc.symm

private theorem show_line (hp : Presents rs xs) (hq : Presents ss ys) (hb : Bounded rs)
    {φ : G →* H} {proj : List ℕ} (hm : ys.map φ = proj.map (word xs))
    {a : ℕ} (hn : a ∈ normalBits rs) {q : List ℕ}
    (hlt : ∀ n ∈ q, n < 2 ^ (rs.length + 1))
    (hmod : q.map (· % 2 ^ rs.length) = proj)
    (hf : checks (Quick.fast (liftCode rs a)) ss q = true) :
    HasLine φ rs xs a := by
  obtain ⟨A,_,vs,hv⟩ := normal_sound hb hn
  obtain ⟨ws,z,hw⟩ := split_lift (G := A) (rs := rs) (b := a) ⟨vs,hv⟩
  obtain ⟨ψ,_,hws,_,_,hker⟩ := hp.project hw hb (liftCode_ok rs a)
  have hz : ψ z = 1 := (hker z).mpr (Or.inr rfl)
  have hlt' : ∀ n ∈ q, n < 2 ^ (liftCode rs a).length := by
    simpa only [liftCode_length] using hlt
  rw [checks_fast hw (liftCode_bounded hb a) ss q hlt'] at hf
  have hr := hw.rels.of_isMap hf
  let f := hq.lift hr
  have hmap : ys.map f = q.map (word (ws ++ [z])) := hq.map_lift hr
  have he : ψ.comp f = φ := by
    apply hq.hom_ext_map
    have comp : ys.map (ψ.comp f) = (ys.map f).map ψ := by rw [List.map_map]; rfl
    rw [comp,hmap,hm,← hmod,List.map_map,List.map_map]
    apply List.map_congr_left
    intro n _
    change ψ (word (ws ++ [z]) n) = word xs (n % 2 ^ rs.length)
    rw [← word_map, List.map_append,hws,List.map_singleton,hz,Mark.word_snoc_one,
      hp.rels.word_mod_code]
  exact ⟨A,_,f,ψ,ws,z,fun x => DFunLike.congr_fun he x,hw,hws,hz⟩

/-- Aus der Prüfung erhält man eine gemeinsame Projektion und sämtliche
eindimensionalen Faktoren über jeder Präsentation der Elterngruppe. -/
theorem showCheck_sound (hb : Bounded rs) (h : showCheck rs ss bs ps = true) :
    ShowsLines rs ss bs := by
  intro H _ xs hp
  obtain ⟨_,hok,hlen,hm,hps⟩ := showCheck_unpack h
  obtain ⟨G,_,ys,hy⟩ := realizes_of_ok hok
  obtain ⟨φ,hφ,hk,he⟩ := show_projection hp hy hlen hm
  refine ⟨G,_,hy.finite,φ,⟨ys,hy⟩,hφ,hk,?_⟩
  intro a ha
  obtain ⟨hn,_,hlt,hmod,hf⟩ := hps a ha
  exact show_line hp hy hb he hn hlt hmod hf

end Gruppen2048.PC
