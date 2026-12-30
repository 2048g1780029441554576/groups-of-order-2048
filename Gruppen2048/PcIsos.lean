module

public import Gruppen2048.PcValid
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fintype.EquivFin

/-! Numerische Isomorphiezertifikate für binäre polyzyklische Präsentationen.

Sind `G` durch `rs` und `H` durch `ss` präsentiert, so beschreibt eine Liste `ys`
von Bitwörtern über `ss` mögliche Bilder der Erzeuger von `G`. Die Prüfung `isMap`
sichert die Relationen, die Prüfung `covers` die Surjektivität. Bei gleicher
Länge der Codes folgt daraus bereits die Bijektivität. -/

@[expose] public section

namespace Gruppen2048.PC

/-- Die Bitwörter `ys` über `ss` erfüllen die Relationen von `rs`. -/
def isMap (rs ss : Code) (ys : List ℕ) : Bool := checks (mul ss) rs ys

/-- Die Wörter `pre` in den Bildern `ys` ergeben der Reihe nach alle Erzeuger
von `ss`. -/
def covers (ss : Code) (ys pre : List ℕ) : Bool :=
  (pre.map (eval (mul ss) ys) == (List.range ss.length).map (fun i => 2 ^ i))

variable {G H : Type} [Group G] [Group H] {rs ss : Code}
  {xs : List G} {zs : List H} {ys pre : List ℕ}

/-! ### Erzeuger und Surjektivität -/

/-- Eine Untergruppe, die alle Einträge einer Liste enthält, enthält auch
alle Bitwörter in dieser Liste. -/
theorem word_mem_of_gens (K : Subgroup H) (h : ∀ z ∈ zs, z ∈ K) :
    ∀ n : ℕ, word zs n ∈ K := by
  induction zs with
  | nil =>
    intro n
    simp only [word]
    exact K.one_mem
  | cons z zs ih =>
    intro n
    rw [List.forall_mem_cons] at h
    have ht : word zs (n >>> 1) ∈ K := ih h.2 (n >>> 1)
    simp only [word]
    split
    · exact K.mul_mem ht h.1
    · exact ht

/-- Ein Homomorphismus, der alle Erzeuger trifft, ist surjektiv. -/
theorem Presents.surjective_of_gens (hq : Presents ss zs) (f : G →* H)
    (h : ∀ z ∈ zs, ∃ g : G, f g = z) : Function.Surjective f := by
  intro a
  obtain ⟨n, rfl⟩ := hq.exists_word_eq a
  exact MonoidHom.mem_range.mp
    (word_mem_of_gens f.range (fun z hz => MonoidHom.mem_range.mpr (h z hz)) n)

/-- Zwischen Gruppen mit gleich langen Präsentationen ist jede surjektive
Abbildung bijektiv. -/
theorem Presents.bijective_of_surjective (hp : Presents rs xs) (hq : Presents ss zs)
    (he : rs.length = ss.length) {f : G → H} (hf : Function.Surjective f) :
    Function.Bijective f := by
  have hc : Fin (2 ^ rs.length) = Fin (2 ^ ss.length) := by rw [he]
  let e : G ≃ H := hp.indexEquiv.symm.trans ((Equiv.cast hc).trans hq.indexEquiv)
  have : Finite G := Finite.of_equiv _ hp.indexEquiv
  have hs : Function.Surjective (e.symm ∘ f) := e.symm.surjective.comp hf
  have hi : Function.Injective (e.symm ∘ f) := Finite.injective_iff_surjective.mpr hs
  exact ⟨hi.of_comp, hf⟩

/-- Ist der durch `ws` bestimmte Homomorphismus surjektiv und sind die Codes
gleich lang, so ist er ein Isomorphismus. -/
theorem Presents.exists_mulEquiv_of_surjective (hp : Presents rs xs)
    (hq : Presents ss zs) (he : rs.length = ss.length) {ws : List H}
    (hr : Relations rs ws) (hs : Function.Surjective (hp.lift hr)) :
    ∃ e : G ≃* H, xs.map e = ws := by
  refine ⟨MulEquiv.ofBijective (hp.lift hr) (hp.bijective_of_surjective hq he hs), ?_⟩
  exact Eq.trans (List.map_congr_left fun a _ => rfl) (hp.map_lift hr)

/-! ### Auswertung der Prüfungen -/

/-- Eine erfolgreiche Prüfung `isMap` liefert die Relationen in `H`. -/
theorem Relations.of_isMap (hq : Relations ss zs) (hm : isMap rs ss ys = true) :
    Relations rs (ys.map (word zs)) := by
  unfold isMap at hm
  exact hq.of_checks hm

/-- Die Bitwörter zu den Zweierpotenzen sind der Reihe nach die Erzeuger. -/
theorem Relations.map_word_two_pow (hq : Relations ss zs) :
    (List.range ss.length).map (fun i => word zs (2 ^ i)) = zs := by
  have hlen := Relations.length hq
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hlen]
  · intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    exact word_single zs j h₂

/-- Eine erfolgreiche Prüfung `covers` stellt die Erzeuger von `H` als Wörter
in den Bildern dar. -/
theorem Relations.of_covers (hq : Relations ss zs) (hc : covers ss ys pre = true) :
    pre.map (word (ys.map (word zs))) = zs := by
  simp only [covers, beq_iff_eq] at hc
  have h := congrArg (List.map (word zs)) hc
  simp only [List.map_map, Function.comp_def, hq.word_eval] at h
  exact Eq.trans h hq.map_word_two_pow

/-! ### Isomorphiezertifikate -/

/-- Zertifikat mit ausdrücklich angegebenen Urbildern `pre` der Erzeuger. -/
theorem Presents.exists_mulEquiv_of_covers (hp : Presents rs xs) (hq : Presents ss zs)
    (he : rs.length = ss.length) (hm : isMap rs ss ys = true)
    (hc : covers ss ys pre = true) :
    ∃ e : G ≃* H, xs.map e = ys.map (word zs) := by
  have hr : Relations rs (ys.map (word zs)) := hq.rels.of_isMap hm
  have hs := hq.rels.of_covers hc
  apply hp.exists_mulEquiv_of_surjective hq he hr
  apply hq.surjective_of_gens
  intro z hz
  have hz' : z ∈ pre.map (word (ys.map (word zs))) := by
    rw [hs]
    exact hz
  obtain ⟨n, _, hn⟩ := List.mem_map.mp hz'
  exact ⟨word xs n, Eq.trans (hp.lift_word hr n) hn⟩

/-- Variante, bei der die Bilder der Erzeuger die Gruppe `H` erzeugen. -/
theorem Presents.exists_mulEquiv_of_closure (hp : Presents rs xs) (hq : Presents ss zs)
    (he : rs.length = ss.length) (hm : isMap rs ss ys = true)
    (h : ∀ z ∈ zs, z ∈ Subgroup.closure ({w | w ∈ ys.map (word zs)} : Set H)) :
    ∃ e : G ≃* H, xs.map e = ys.map (word zs) := by
  have hr : Relations rs (ys.map (word zs)) := hq.rels.of_isMap hm
  have hle : Subgroup.closure ({w | w ∈ ys.map (word zs)} : Set H) ≤
      (hp.lift hr).range := by
    rw [Subgroup.closure_le]
    intro w hw
    have hw' : w ∈ ys.map (word zs) := by
      simpa only [Set.mem_ofPred_eq] using hw
    have hw'' : w ∈ xs.map (hp.lift hr) := by
      rw [hp.map_lift hr]
      exact hw'
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hw''
    exact SetLike.mem_coe.mpr (MonoidHom.mem_range.mpr ⟨x, hx⟩)
  apply hp.exists_mulEquiv_of_surjective hq he hr
  apply hq.surjective_of_gens
  intro z hz
  exact MonoidHom.mem_range.mp (hle (h z hz))

/-- Reine Isomorphieaussage für das Zählen von Isomorphieklassen. -/
theorem Presents.nonempty_mulEquiv_of_covers (hp : Presents rs xs)
    (hq : Presents ss zs) (he : rs.length = ss.length)
    (hm : isMap rs ss ys = true) (hc : covers ss ys pre = true) :
    Nonempty (G ≃* H) := by
  obtain ⟨e, _⟩ := hp.exists_mulEquiv_of_covers hq he hm hc
  exact ⟨e⟩

end Gruppen2048.PC
