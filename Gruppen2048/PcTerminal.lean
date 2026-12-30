module

public import Gruppen2048.PcLast
public import Gruppen2048.PcShapeLift
public import Gruppen2048.PcNormal

/-!
# Verlängerung eines Profils um eine eindimensionale letzte Schicht

Der letzte Erzeuger der Elternpräsentation erzeugt deren letzte Schicht.
Eine Hebung verlängert das Profil genau dann, wenn der entsprechende
Erzeuger in der neuen Präsentation ein nichttriviales Quadrat hat oder
mit einem anderen Erzeuger nicht vertauscht.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Test auf Quadrat eins und Zentralität des i-ten Erzeugers. -/
def terminal (rs : Code) (i : ℕ) : Bool :=
  mul rs (2 ^ i) (2 ^ i) == 0 &&
    (List.range rs.length).all (fun j =>
      mul rs (2 ^ j) (2 ^ i) == mul rs (2 ^ i) (2 ^ j))

/-- Der bisher letzte Erzeuger erzeugt beim Heben eine neue Schicht. -/
def grows (rs : Code) (bits : ℕ) : Bool :=
  !terminal (liftCode rs bits) (rs.length - 1)

variable {G H : Type} [Group G] [Group H] {p : List ℕ} {rs : Code}
  {xs : List H} {y : H} {ys : List G} {z : G} {bits : ℕ}

private theorem word_inj (hp : Presents rs ys) {a b : ℕ} (ha : a < 2 ^ rs.length)
    (hb : b < 2 ^ rs.length) : word ys a = word ys b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have he : (⟨a, ha⟩ : Fin (2 ^ rs.length)) = ⟨b, hb⟩ := hp.bij.1 h
  exact congrArg Fin.val he

theorem Presents.terminal_iff (hp : Presents rs ys) (hb : Bounded rs) (i : ℕ)
    (hi : i < rs.length) :
    terminal rs i = true ↔
      word ys (2 ^ i) ^ 2 = 1 ∧ word ys (2 ^ i) ∈ Subgroup.center G := by
  have hi' : 2 ^ i < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide) hi
  simp only [terminal, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  rw [hp.mem_center_iff]
  apply and_congr
  · rw [← word_inj hp (hb.mul_lt hi' hi') (Nat.two_pow_pos _), hp.rels.word_mul,
      word_zero, sq]
  · have hj (j : ℕ) (hj : j < rs.length) :
        mul rs (2 ^ j) (2 ^ i) = mul rs (2 ^ i) (2 ^ j) ↔
        word ys (2 ^ j) * word ys (2 ^ i) = word ys (2 ^ i) * word ys (2 ^ j) := by
      have hj' : 2 ^ j < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide) hj
      rw [← word_inj hp (hb.mul_lt hj' hi') (hb.mul_lt hi' hj'),
        hp.rels.word_mul, hp.rels.word_mul]
    constructor
    · intro h x hx
      obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hx
      have hjs : j < rs.length := by rwa [← hp.rels.length]
      simpa only [word_single ys j hj'] using (hj j hjs).mp (h j hjs)
    · intro h j hj'
      have hjs : j < ys.length := by rwa [hp.rels.length]
      apply (hj j hj').mpr
      rw [word_single ys j hjs]
      exact h _ (List.getElem_mem hjs)

/-- Aus der expliziten Beschreibung des Kerns folgt seine Ordnung. -/
theorem card_ker_of_pair (π : G →* H) (hz : z ≠ 1)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) : Nat.card π.ker = 2 := by
  refine (Nat.card_eq_two_iff' (1 : π.ker)).mpr
    ⟨⟨z, (hk z).mpr (Or.inr rfl)⟩, fun h => hz (congrArg Subtype.val h), ?_⟩
  intro u hu
  exact Subtype.ext (((hk u).mp u.property).resolve_left (fun h => hu (Subtype.ext h)))

/-- Das explizite Kernelement hat Quadrat eins. -/
theorem sq_of_ker_pair (π : G →* H) (hz : z ≠ 1)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) : z ^ 2 = 1 := by
  have hz' : π z = 1 := (hk z).mpr (Or.inr rfl)
  rcases (hk (z ^ 2)).mp (by rw [map_pow, hz', one_pow]) with h | h
  · exact h
  · exact absurd (mul_left_cancel ((sq z).symm.trans (h.trans (mul_one z).symm))) hz

/-- Bei erfolgreicher Verlängerung besteht die letzte Schicht aus dem
Einselement und dem neu angehängten Erzeuger. -/
theorem Presents.lift_last (hp : Presents rs xs) (hh : HasShape H p)
    (hb : Bounded rs) (hq : Presents (liftCode rs bits) (ys ++ [z]))
    (hg : HasShape G (p ++ [1])) :
    ∀ v : G, v ∈ series G p.length ↔ v = 1 ∨ v = z := by
  have : Finite G := Finite.of_equiv _ hq.indexEquiv
  obtain ⟨π, hπ, _, hz, _, hk⟩ := hp.project hq hb (liftCode_ok rs bits)
  rw [← hg.ker_eq hh π hπ (card_ker_of_pair π hz hk)]
  exact hk

/-- Beim Heben entspricht das bisher letzte Bit der gewünschten Hebung von y. -/
private theorem project_last (hp : Presents rs (xs ++ [y]))
    (π : G →* H) (hmap : ys.map π = xs ++ [y]) (z : G) :
    π (word (ys ++ [z]) (2 ^ (rs.length - 1))) = y := by
  have he : rs.length = xs.length + 1 := by simpa using hp.rels.length.symm
  have hl : ys.length = xs.length + 1 := by simpa using congrArg List.length hmap
  have ht : 2 ^ xs.length < 2 ^ ys.length := by
    rw [hl]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  rw [he, Nat.add_sub_cancel, (Extension.append_word ys z _ ht).1,
    ← word_map π, hmap, Extension.append_last]

/-- Der ausführbare Test entscheidet exakt, ob der Lift das Profil verlängert. -/
theorem Presents.grows_iff (hp : Presents rs (xs ++ [y])) (hh : HasShape H (p ++ [1]))
    (hs : ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y) (hb : Bounded rs)
    (hq : Presents (liftCode rs bits) (ys ++ [z])) :
    HasShape G ((p ++ [1]) ++ [1]) ↔ grows rs bits = true := by
  have : Finite G := Finite.of_equiv _ hq.indexEquiv
  have : Finite H := Finite.of_equiv _ hp.indexEquiv
  obtain ⟨π, hπ, hmap, hz, hc, hk⟩ := hp.project hq hb (liftCode_ok rs bits)
  have hi : rs.length - 1 < (liftCode rs bits).length := by rw [liftCode_length]; omega
  have hl := next_series_trivial_iff_center p.length π hπ
    (word (ys ++ [z]) (2 ^ (rs.length - 1))) z (sq_of_ker_pair π hz hk) hc hk
    (by rw [project_last hp π hmap z]; exact hs)
  rw [hh.lift_iff π hπ (card_ker_of_pair π hz hk), List.length_append, List.length_singleton,
    grows, Bool.not_eq_true', ← Bool.not_eq_true, hq.terminal_iff (liftCode_bounded hb bits) _ hi]
  exact not_congr hl

/-- Der angehängte Erzeuger ist zugleich die Auszeichnung für den nächsten Test. -/
theorem Presents.grows_last (hp : Presents rs (xs ++ [y])) (hh : HasShape H (p ++ [1]))
    (hs : ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y) (hb : Bounded rs)
    (hq : Presents (liftCode rs bits) (ys ++ [z])) (h : grows rs bits = true) :
    ∀ v : G, v ∈ series G (p ++ [1]).length ↔ v = 1 ∨ v = z :=
  hp.lift_last hh hb hq ((hp.grows_iff hh hs hb hq).mpr h)

end Gruppen2048.PC
