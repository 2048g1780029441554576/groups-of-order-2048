module

public import Gruppen2048.PcSpaceFamily

/-! Summen und Anzahlen über Teiltypen von `Fin n` werden auf gefilterte
Listen zurückgeführt. Damit lassen sich Fixpunktsummen direkt an den
Matrixlisten ausrechnen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Das Filtern einer Liste vor dem Summieren entspricht dem Summieren mit
Nullen an den verworfenen Stellen. -/
theorem list_sum_filter (test : List ℕ → Bool) (g : List ℕ → ℕ) (ms : List (List ℕ)) :
    ((ms.filter test).map g).sum =
      (ms.map (fun x => if test x = true then g x else 0)).sum := by
  induction ms with
  | nil => simp
  | cons x xs ih =>
    cases hx : test x with
    | false =>
      have hn : ¬ test x = true := by simp [hx]
      rw [List.filter_cons_of_neg hn, List.map_cons, List.sum_cons, ih]
      simp [hx]
    | true =>
      rw [List.filter_cons_of_pos hx, List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]
      simp [hx]

/-- Die Summe aus lauter Einsen ist die Länge der Liste. -/
theorem list_sum_ones (l : List (List ℕ)) :
    (l.map (fun _ => (1 : ℕ))).sum = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

/-- Die Filterformel für eine beliebige endliche Struktur auf dem Teiltyp. -/
theorem sum_from_filter_fintype {n : ℕ} {ms : List (List ℕ)} {p : Fin n → Prop}
    [Fintype {i : Fin n // p i}]
    (f : {i : Fin n // p i} → ℕ) (g : List ℕ → ℕ) (test : List ℕ → Bool)
    (hl : ms.length = n) (hp : ∀ i : Fin n, p i ↔ test ms[i.val]! = true)
    (h : ∀ i : {i : Fin n // p i}, f i = g ms[i.val.val]!) :
    (∑ i, f i) = ((ms.filter test).map g).sum := by
  -- Der Teiltyp besteht genau aus den Indizes, die den Test bestehen.
  have hs : ∀ i : Fin n,
      i ∈ (Finset.univ : Finset (Fin n)).filter
        (fun i : Fin n => test ms[i.val]! = true) ↔ p i := by
    intro i
    rw [Finset.mem_filter]
    exact ⟨fun hi => (hp i).mpr hi.2, fun hi => ⟨Finset.mem_univ i, (hp i).mp hi⟩⟩
  calc
    (∑ i, f i) = ∑ i : {i : Fin n // p i}, g ms[i.val.val]! :=
      Finset.sum_congr rfl (fun i _ => h i)
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i : Fin n => test ms[i.val]! = true), g ms[i.val]! :=
      Eq.symm (Finset.sum_subtype _ hs (fun i : Fin n => g ms[i.val]!))
    _ = ∑ i : Fin n, (if test ms[i.val]! = true then g ms[i.val]! else 0) :=
      Finset.sum_filter _ _
    _ = ((ms.filter test).map g).sum := by
      rw [list_sum_filter]
      exact sum_from_list
        (fun i : Fin n => if test ms[i.val]! = true then g ms[i.val]! else 0)
        (fun x => if test x = true then g x else 0) hl (fun _ => rfl)

/-- Eine Summe über einen Teiltyp von `Fin n` ist die Summe über die
gefilterte Liste. -/
theorem sum_from_filter {n : ℕ} {ms : List (List ℕ)} {p : Fin n → Prop}
    (f : {i : Fin n // p i} → ℕ) (g : List ℕ → ℕ) (test : List ℕ → Bool)
    (hl : ms.length = n) (hp : ∀ i : Fin n, p i ↔ test ms[i.val]! = true)
    (h : ∀ i : {i : Fin n // p i}, f i = g ms[i.val.val]!) :
    letI := Fintype.ofFinite {i : Fin n // p i}
    (∑ i, f i) = ((ms.filter test).map g).sum := by
  letI : Fintype {i : Fin n // p i} := Fintype.ofFinite {i : Fin n // p i}
  exact sum_from_filter_fintype f g test hl hp h

/-- Die Anzahl der Elemente eines Teiltyps von `Fin n` ist die Länge der
gefilterten Liste. -/
theorem card_from_filter {n : ℕ} {ms : List (List ℕ)} {p : Fin n → Prop}
    (test : List ℕ → Bool) (hl : ms.length = n)
    (hp : ∀ i : Fin n, p i ↔ test ms[i.val]! = true) :
    Nat.card {i : Fin n // p i} = (ms.filter test).length := by
  letI : Fintype {i : Fin n // p i} := Fintype.ofFinite {i : Fin n // p i}
  calc
    Nat.card {i : Fin n // p i} = Fintype.card {i : Fin n // p i} :=
      Nat.card_eq_fintype_card
    _ = ∑ _i : {i : Fin n // p i}, (1 : ℕ) := by simp
    _ = ((ms.filter test).map (fun _ => (1 : ℕ))).sum :=
      sum_from_filter (fun _ => 1) (fun _ => 1) test hl hp (fun _ => rfl)
    _ = (ms.filter test).length := list_sum_ones _

end Gruppen2048.Binary.Space
