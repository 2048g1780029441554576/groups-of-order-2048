module

public import Gruppen2048.PcValid
public import Mathlib.Algebra.Group.Pi.Basic

/-!
Konsistenz einer Präsentation durch Trennung von Wörtern.

Es genügt, je zwei verschiedene Bitwörter in irgendeiner Gruppe zu trennen, in der
die Relationen gelten. Das Produkt aller dieser Gruppen trennt dann alle Wörter
gleichzeitig, und die rechnerische Prüfung `ok` ist erfüllt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine Gruppe mit Erzeugern, in der die Relationen gelten und in der die
Wörter zu `a` und `b` verschieden sind. -/
structure SeparatingModel (rs : Code) (a b : ℕ) : Type 1 where
  G : Type
  grp : Group G
  xs : List G
  rels : @Relations G grp rs xs
  separates : @word G grp xs a ≠ @word G grp xs b

/-- Paare verschiedener Bitwörter im zulässigen Bereich. -/
abbrev DistinctWords (rs : Code) : Type :=
  {p : ℕ × ℕ // p.1 < 2 ^ rs.length ∧ p.2 < 2 ^ rs.length ∧ p.1 ≠ p.2}

/-- Eine nichtleere Liste besteht aus Kopf und Rest. -/
theorem headD_cons_tail_of_length {A : Type} {n : ℕ} (d : A) :
    ∀ l : List A, l.length = n + 1 → l.headD d :: l.tail = l
  | [], h => by simp at h
  | _ :: _, _ => rfl

variable {I : Type} {G : I → Type}

/-- Listen gleicher Länge in einem Produkt sind gleich, wenn alle Projektionen
gleich sind. Die Längenbedingung wird bei leerer Indexmenge gebraucht. -/
theorem list_pi_ext {us vs : List (∀ i, G i)} (hl : us.length = vs.length)
    (h : ∀ i, us.map (fun g : (∀ j, G j) => g i) = vs.map (fun g : (∀ j, G j) => g i)) :
    us = vs := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons v vs => simp at hl
  | cons u us ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have hc : ∀ i, u i = v i ∧
          us.map (fun g : (∀ j, G j) => g i) = vs.map (fun g : (∀ j, G j) => g i) := by
        intro i
        have hi := h i
        simp only [List.map_cons, List.cons.injEq] at hi
        exact hi
      have hl' : us.length = vs.length := by
        simp only [List.length_cons] at hl
        omega
      have h1 : u = v := funext fun i => (hc i).1
      have h2 : us = vs := ih hl' fun i => (hc i).2
      rw [h1, h2]

variable [∀ i, Group (G i)]

/-- Wörter in einem Produkt werden komponentenweise ausgewertet. -/
theorem word_pi_apply (ys : List (∀ i, G i)) (a : ℕ) (i : I) :
    word (ys.map (fun g : (∀ j, G j) => g i)) a = word ys a i := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    change (if a.testBit 0 = true
        then word (ys.map (fun g : (∀ j, G j) => g i)) (a >>> 1) * y i
        else word (ys.map (fun g : (∀ j, G j) => g i)) (a >>> 1)) =
      (if a.testBit 0 = true then word ys (a >>> 1) * y else word ys (a >>> 1)) i
    by_cases h : a.testBit 0 = true
    · rw [ite_eq_left h, ite_eq_left h]
      have e := congrArg (fun z : G i => z * y i) (ih (a >>> 1))
      exact e
    · rw [ite_eq_right h, ite_eq_right h]
      exact ih (a >>> 1)

/-- Gelten die Relationen in jeder Komponente, so gelten sie im Produkt. -/
theorem relations_pi {rs : Code} {ys : List (∀ i, G i)} (hb : Bounded rs)
    (hl : ys.length = rs.length)
    (h : ∀ i, Relations rs (ys.map (fun g : (∀ j, G j) => g i))) :
    Relations rs ys := by
  induction rs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact True.intro
    | cons y ys => simp at hl
  | cons r rs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [Bounded] at hb
      have hl' : ys.length = rs.length := by
        simp only [List.length_cons] at hl
        omega
      have hc : ∀ i, Relations rs (ys.map (fun g : (∀ j, G j) => g i)) ∧
          y i ^ 2 = word (ys.map (fun g : (∀ j, G j) => g i)) r.sq ∧
          (ys.map (fun g : (∀ j, G j) => g i)).map (fun z => y i * z * (y i)⁻¹) =
            r.images.map (word (ys.map (fun g : (∀ j, G j) => g i))) := by
        intro i
        have hi := h i
        rw [List.map_cons] at hi
        exact hi
      change Relations rs ys ∧ y ^ 2 = word ys r.sq ∧
        ys.map (fun z => y * z * y⁻¹) = r.images.map (word ys)
      refine ⟨ih hb.1 hl' (fun i => (hc i).1), ?_, ?_⟩
      · -- Die Quadratregel wird in jeder Komponente abgelesen.
        funext i
        have e := (hc i).2.1
        rw [word_pi_apply] at e
        exact e
      · -- Ebenso die Konjugationsregeln.
        apply list_pi_ext
        · rw [List.length_map, List.length_map, hl', hb.2.1]
        · intro i
          have e := (hc i).2.2
          have hw : word (ys.map (fun g : (∀ j, G j) => g i)) = fun a => word ys a i :=
            funext fun a => word_pi_apply ys a i
          rw [List.map_map, hw] at e
          rw [List.map_map, List.map_map]
          exact e

/-- Fasst eine Familie von Listen zu einer Liste der Länge `n` im Produkt zusammen.
Fehlende Einträge werden durch `1` ersetzt. -/
def joinLists : ℕ → (∀ i, List (G i)) → List (∀ i, G i)
  | 0, _ => []
  | n + 1, xs => (fun i => (xs i).headD 1) :: joinLists n (fun i => (xs i).tail)

theorem length_joinLists (n : ℕ) (xs : ∀ i, List (G i)) :
    (joinLists n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => (xs i).tail)
    simp only [joinLists, List.length_cons, e]

/-- Die Projektionen der zusammengefassten Liste sind die Ausgangslisten. -/
theorem map_joinLists (i : I) (n : ℕ) (xs : ∀ i, List (G i))
    (h : ∀ j, (xs j).length = n) :
    (joinLists n xs).map (fun g : (∀ j, G j) => g i) = xs i := by
  induction n generalizing xs with
  | zero =>
    cases hx : xs i with
    | nil => rfl
    | cons a as =>
      have hi := h i
      rw [hx] at hi
      simp at hi
  | succ n ih =>
    have ht : ∀ j, ((xs j).tail).length = n := by
      intro j
      have hj := h j
      simp only [List.length_tail]
      omega
    have e : (joinLists n (fun j => (xs j).tail)).map (fun g : (∀ j, G j) => g i) =
        (xs i).tail := ih (fun j => (xs j).tail) ht
    calc (joinLists (n + 1) xs).map (fun g : (∀ j, G j) => g i)
        = (xs i).headD 1 ::
            (joinLists n (fun j => (xs j).tail)).map (fun g : (∀ j, G j) => g i) := rfl
      _ = (xs i).headD 1 :: (xs i).tail := by rw [e]
      _ = xs i := headD_cons_tail_of_length (1 : G i) (xs i) (h i)

/-- Komponenten eines Worts in den gemeinsamen Erzeugern. -/
theorem word_joinLists {n : ℕ} {xs : ∀ i, List (G i)}
    (h : ∀ j, (xs j).length = n) (i : I) (a : ℕ) :
    word (joinLists n xs) a i = word (xs i) a := by
  rw [← word_pi_apply (joinLists n xs) a i, map_joinLists i n xs h]

/-- Die gemeinsamen Erzeuger im Produkt erfüllen die Relationen. -/
theorem relations_joinLists {rs : Code} (hb : Bounded rs) (xs : ∀ i, List (G i))
    (h : ∀ i, Relations rs (xs i)) : Relations rs (joinLists rs.length xs) := by
  refine relations_pi hb (length_joinLists rs.length xs) ?_
  intro i
  rw [map_joinLists i rs.length xs (fun j => Relations.length (h j))]
  exact h i

/-- Trennt die Familie alle Paare von Wörtern, so sind die Wörter im Produkt
eindeutig. -/
theorem uniqueWords_joinLists {rs : Code} (xs : ∀ i, List (G i))
    (h : ∀ i, Relations rs (xs i))
    (hs : ∀ a b : ℕ, a < 2 ^ rs.length → b < 2 ^ rs.length → a ≠ b →
      ∃ i, word (xs i) a ≠ word (xs i) b) :
    UniqueWords rs (joinLists rs.length xs) := by
  intro a b ha hb he
  have hl : ∀ j, (xs j).length = rs.length := fun j => Relations.length (h j)
  refine Classical.byContradiction fun hab => ?_
  obtain ⟨i, hi⟩ := hs a b ha hb hab
  exact hi ((word_joinLists hl i a).symm.trans
    ((congrFun he i).trans (word_joinLists hl i b)))

/-- Konsistenz aus einer trennenden Familie von Gruppen. -/
theorem ok_of_family {rs : Code} (hb : Bounded rs) (xs : ∀ i, List (G i))
    (h : ∀ i, Relations rs (xs i))
    (hs : ∀ a b : ℕ, a < 2 ^ rs.length → b < 2 ^ rs.length → a ≠ b →
      ∃ i, word (xs i) a ≠ word (xs i) b) :
    ok rs = true :=
  Relations.ok (relations_joinLists hb xs h) (uniqueWords_joinLists xs h hs) hb

/-- Lassen sich je zwei verschiedene Bitwörter in einer passenden Gruppe trennen,
so ist die Präsentation konsistent. Die Gruppe darf vom Paar abhängen. -/
theorem ok_of_word_separation {rs : Code} (hb : Bounded rs)
    (hs : ∀ a b : ℕ, a < 2 ^ rs.length → b < 2 ^ rs.length → a ≠ b →
      ∃ (H : Type) (_ : Group H) (xs : List H), Relations rs xs ∧ word xs a ≠ word xs b) :
    ok rs = true := by
  have hm : ∀ p : DistinctWords rs, Nonempty (SeparatingModel rs p.1.1 p.1.2) := by
    intro p
    obtain ⟨H, g, xs, hr, hn⟩ := hs p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    exact ⟨⟨H, g, xs, hr, hn⟩⟩
  -- Zu jedem Paar wird ein trennendes Modell ausgewählt.
  have hM : Nonempty (∀ p : DistinctWords rs, SeparatingModel rs p.1.1 p.1.2) :=
    ⟨fun p => Classical.choice (hm p)⟩
  obtain ⟨M⟩ := hM
  refine @ok_of_family (DistinctWords rs) (fun p => (M p).G) (fun p => (M p).grp) rs hb
    (fun p => (M p).xs) (fun p => (M p).rels) ?_
  intro a b ha hb' hab
  exact ⟨⟨(a, b), ha, hb', hab⟩, (M ⟨(a, b), ha, hb', hab⟩).separates⟩

end Gruppen2048.PC
