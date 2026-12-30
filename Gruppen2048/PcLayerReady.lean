module

public import Gruppen2048.PcLayerTerminal
public import Gruppen2048.PcLastLayer
public import Gruppen2048.PcMarkWords

/-!
# Wachstumstest nach einer letzten Schicht beliebiger Dimension

Eine Präsentation der Erweiterung lässt die ersten Erzeuger auf die
vorgegebene Präsentation der Elterngruppe abbilden und die letzten k
Erzeuger auf die Eins. Die Eindeutigkeit der Normalwörter in der
Elterngruppe zeigt, dass die letzten k Erzeuger den Kern ausschöpfen.
Für den nächsten Schritt prüfen wir alle k Hebungen auf Zentralität und
Quadrat eins.
-/

@[expose] public section

namespace Gruppen2048.PC

def growsLayer (n k : ℕ) (ss : Code) (a : ℕ) : Bool :=
  !((List.range k).all fun j => terminal (liftCode ss a) (n+j))

variable {G H : Type} [Group G] [Group H] {rs ss : Code} {xs : List H} {ys : List G}
  {p : List ℕ} {n k : ℕ}

/-- Im Normalwort steht das Endstück links vom Anfangsstück. -/
theorem word_append (us vs : List G) (a : ℕ) :
    word (us ++ vs) a = word vs (a >>> us.length) * word us a := by
  induction us generalizing a with
  | nil => simp [word]
  | cons u us ih =>
    rw [List.cons_append, word, word, List.length_cons,
      Nat.add_comm us.length, Nat.shiftRight_add, ih]
    split <;> simp only [mul_assoc]

/-- Löscht eine Projektion genau die letzten k Positionen der
Erzeugerliste, so besteht ihr Kern aus den Wörtern dieses Endstücks. -/
theorem Presents.layer_projection (hp : Presents rs xs) (hq : Presents ss ys)
    (hlen : ss.length = rs.length + k)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true) :
    ∃ π : G →* H, Function.Surjective π ∧ Nat.card π.ker = 2 ^ k ∧
      (ys.take rs.length).map π = xs ∧
      ∀ v : G, v ∈ π.ker ↔ ∃ i : ℕ, v = word (ys.drop rs.length) i := by
  have hr : Relations ss (xs ++ List.replicate k 1) := by
    have h := hp.rels.of_isMap hm
    rw [List.map_append, List.map_replicate, word_zero,
      show (Mark.ident rs.length).map (word xs) = xs from Mark.substW_ident hp.rels] at h
    exact h
  let π := hq.lift hr
  have hmap : ys.map π = xs ++ List.replicate k 1 := hq.map_lift hr
  have hlength : ys.length = rs.length + k := hq.rels.length.trans hlen
  have hsplit : (ys.take rs.length).map π ++ (ys.drop rs.length).map π =
      xs ++ List.replicate k 1 := by
    rw [← List.map_append, List.take_append_drop, hmap]
  obtain ⟨hl,ht⟩ := List.append_inj' hsplit (by simp [hlength])
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨i,rfl⟩ := hp.exists_word_eq x
    exact ⟨word (ys.take rs.length) i,by rw [← word_map,hl]⟩
  have hk : Nat.card π.ker = 2 ^ k := by
    have h := Subgroup.card_ker_mul_card_range π
    rw [MonoidHom.range_eq_top.mpr hπ, Subgroup.card_top, hp.card, hq.card, hlen,
      pow_add, Nat.mul_comm (2 ^ rs.length)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  have htail (i : ℕ) : word (ys.drop rs.length) i ∈ π.ker := by
    apply word_mem_of_gens
    intro v hv
    have hm' : π v ∈ (ys.drop rs.length).map π := List.mem_map_of_mem hv
    rw [ht, List.mem_replicate] at hm'
    exact MonoidHom.mem_ker.mpr hm'.2
  refine ⟨π,hπ,hk,hl,fun v => ⟨?_,?_⟩⟩
  · intro hv
    obtain ⟨i,rfl⟩ := hq.exists_word_eq v
    have low : (ys.take rs.length).length = rs.length :=
      List.length_take_of_le (by omega)
    have hw : word ys i =
        word (ys.drop rs.length) (i >>> rs.length) * word (ys.take rs.length) i := by
      simpa only [List.take_append_drop,low] using
        word_append (ys.take rs.length) (ys.drop rs.length) i
    rw [MonoidHom.mem_ker, hw, map_mul, MonoidHom.mem_ker.mp (htail _),
      one_mul, ← word_map, hl] at hv
    have hi := hp.eq_zero_of_word_eq_one (Nat.mod_lt i (Nat.two_pow_pos _))
      ((hp.rels.word_mod_code i).trans hv)
    refine ⟨i >>> rs.length,?_⟩
    rw [hw, ← word_mod (ys.take rs.length) i, low, hi, word_zero, mul_one]
  · rintro ⟨i,rfl⟩
    exact htail i

/-- Das letzte Glied der Reihe besteht aus den Wörtern der letzten k
Erzeuger. -/
theorem Presents.layer_tail (hp : Presents rs xs) (hh : HasShape H p)
    (hq : Presents ss ys) (hg : HasShape G (p ++ [k])) (hlen : ss.length = rs.length + k)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true) :
    ∀ v : G, v ∈ series G p.length ↔ ∃ i : ℕ, v = word (ys.drop rs.length) i := by
  have : Finite G := hq.finite
  obtain ⟨π,hπ,hk,_,ht⟩ := hp.layer_projection hq hlen hm
  rw [← hg.layer_ker_eq hh π hπ hk]
  exact ht

/-- Die Auswertung aller k Einzeltests ist äquivalent zur Prüfung
sämtlicher Elemente der angehobenen Teilliste. -/
private theorem terminal_layer_iff {z : G} {a : ℕ}
    (hq : Presents (liftCode rs a) (ys ++ [z])) (hb : Bounded rs)
    (hlen : rs.length = n + k) :
    ((List.range k).all fun j => terminal (liftCode rs a) (n+j)) = true ↔
      ∀ u ∈ ys.drop n, u ^ 2 = 1 ∧ u ∈ Subgroup.center G := by
  have hy : ys.length = n + k := by simpa [hlen] using hq.rels.length
  have hd : (ys.drop n).length = k := by simp [hy]
  have hterm (j : ℕ) (hj : j < (ys.drop n).length) :
      terminal (liftCode rs a) (n+j) = true ↔
        (ys.drop n)[j] ^ 2 = 1 ∧ (ys.drop n)[j] ∈ Subgroup.center G := by
    have hlt : n+j < ys.length := by omega
    rw [hq.terminal_iff (liftCode_bounded hb a) _ (by rw [liftCode_length]; omega),
      word_single _ _ (by simp; omega), List.getElem_append_left hlt, List.getElem_drop]
  rw [List.all_eq_true]
  constructor
  · intro h u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hu
    exact (hterm j hj).mp (h j (List.mem_range.mpr (by omega)))
  · intro h j hj
    have hlt : j < (ys.drop n).length := by rw [hd]; exact List.mem_range.mp hj
    exact (hterm j hlt).mpr (h _ (List.getElem_mem hlt))

/-- Ist das letzte Glied durch die letzten k Positionen dargestellt,
entscheidet der Test die Verlängerung des Profils. -/
theorem Presents.growsLayer_iff {z : G} {a : ℕ}
    (hp : Presents rs xs) (hh : HasShape H (p ++ [k])) (hlen : rs.length = n + k)
    (ht : ∀ v : H, v ∈ series H p.length ↔ ∃ i : ℕ, v = word (xs.drop n) i)
    (hb : Bounded rs) (hq : Presents (liftCode rs a) (ys ++ [z])) :
    HasShape G ((p ++ [k]) ++ [1]) ↔ growsLayer n k rs a = true := by
  have : Finite G := hq.finite
  have : Finite H := hp.finite
  obtain ⟨π,hπ,hmap,hz,hc,hker⟩ := hp.project hq hb (liftCode_ok rs a)
  have he : (ys.drop n).map π = xs.drop n := by rw [List.map_drop,hmap]
  have hin (u : G) (hu : u ∈ ys.drop n) : π u ∈ series H p.length := by
    have hmem : π u ∈ (ys.drop n).map π := List.mem_map_of_mem hu
    rw [he] at hmem
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hmem
    exact (ht _).mpr ⟨2 ^ i,hi'.symm.trans (word_single _ _ hi).symm⟩
  have hall (v : H) (hv : v ∈ series H p.length) :
      ∃ i : ℕ, v = word ((ys.drop n).map π) i := by
    rw [he]
    exact (ht _).mp hv
  have hend := next_series_trivial_list p.length π hπ (ys.drop n) z
    (sq_of_ker_pair π hz hker) hc hker hin hall
  rw [hh.lift_iff π hπ (card_ker_of_pair π hz hker), List.length_append, List.length_singleton,
    growsLayer, Bool.not_eq_true', ← Bool.not_eq_true, terminal_layer_iff hq hb hlen]
  exact not_congr hend

/-- Eine geprüfte Projektion auf die ersten Positionen liefert den
vollständigen Wachstumstest für jede weitere eindimensionale Hebung. -/
theorem layer_ready (hp : Presents rs xs) (hh : HasShape H p)
    (hq : Presents ss ys) (hg : HasShape G (p ++ [k])) (hs : Bounded ss)
    (hlen : ss.length = rs.length + k)
    (hm : isMap ss rs (Mark.ident rs.length ++ List.replicate k 0) = true) :
    Ready (p ++ [k]) (growsLayer rs.length k) ss := by
  have ht := hp.layer_tail hh hq hg hlen hm
  refine ⟨hs,?_⟩
  intro K _ bits zs z hw
  have h := hq.growsLayer_iff hg hlen ht hs hw
  exact ⟨h,fun hgrows => hq.lift_last hg hs hw (h.mpr hgrows)⟩

end Gruppen2048.PC
