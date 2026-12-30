module

public import Gruppen2048.Pc42212Finish

/-!
Prüfung der Rechtsmultiplikation über beliebige Zugriffsfunktionen.
Matrizen, Permutation und Inverse werden nur als Funktionen auf den
Indizes benutzt. Jede ausgeglichene Nachschlagefunktion kann daher
eingesetzt werden, ohne dass ihre Bauart hier bekannt sein muss.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Eintragsweise Prüfung der Rechtsmultiplikation. Dabei liest `f` die
Matrizen, `p` die Permutation und `q` ihre Inverse. -/
def readRight (n : ℕ) (f : ℕ → List ℕ) (u : List ℕ) (p q : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (p i < n) && (q (p i) == i) && (f (p i) == u.map (applyBits (f i)))

/-- Die boolesche Prüfung als Konjunktion dreier Aussagen. -/
theorem readRight_iff {n : ℕ} {f : ℕ → List ℕ} {u : List ℕ} {p q : ℕ → ℕ} {i : ℕ} :
    readRight n f u p q i = true ↔
      p i < n ∧ q (p i) = i ∧ f (p i) = u.map (applyBits (f i)) := by
  simp only [readRight, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Die Prüfung über Blockzugriffe ist ein Spezialfall von `readRight`. -/
theorem rightEntry_eq_readRight (n : ℕ) (ms : List (List (List ℕ))) (u : List ℕ)
    (perm inv : List (List ℕ)) (i : ℕ) :
    rightEntry n ms u perm inv i =
      readRight n (atBlock ms) u (atBlock perm) (atBlock inv) i := rfl

/-- Zugriff auf eine Liste, die durch Tabellieren einer Funktion entsteht. -/
private theorem get_map_range {α : Type} [Inhabited α] {n i : ℕ} (g : ℕ → α) (hi : i < n) :
    ((List.range n).map g)[i]! = g i := by
  simp [hi]

/-- Eine Prüfung ab dem Index `0` gilt für jeden Index unterhalb der Schranke. -/
theorem Confirm.entry {g : ℕ → Bool} {n i : ℕ} (h : Confirm g 0 n) (hi : i < n) :
    g i = true :=
  List.all_eq_true.mp (Confirm.all h) i (List.mem_range.mpr hi)

/-- Fassung von `rightCheck_of_index` für beliebige Zugriffsfunktionen. Es genügt,
dass die Funktionen unterhalb von `n` mit den flachen Listen übereinstimmen. -/
theorem rightCheck_of_read {n : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    {f : ℕ → List ℕ} {p q : ℕ → ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (hp : ∀ i < n, p i = perm[i]!)
    (hq : ∀ i < n, q i = inv[i]!)
    (hc : ∀ i < n, readRight n f u p q i = true) :
    rightCheck n ms u perm inv = true := by
  unfold rightCheck
  refine List.all_eq_true.mpr ?_
  intro i hi
  have hin : i < n := List.mem_range.mp hi
  obtain ⟨h1, h2, h3⟩ := readRight_iff.mp (hc i hin)
  -- Die Schranke `h1` erlaubt den Zugriff an der Stelle `p i`.
  rw [hq (p i) h1, hp i hin] at h2
  rw [hm (p i) h1, hm i hin, hp i hin] at h3
  rw [hp i hin] at h1
  change (decide (perm[i]! < n) && (inv[perm[i]!]! == i) &&
      (ms[perm[i]!]! == u.map (applyBits ms[i]!))) = true
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true h1, beq_iff_eq.mpr h2⟩, beq_iff_eq.mpr h3⟩

/-- Fassung mit vorgegebenen flachen Listen für Permutation und Inverse. -/
theorem Confirm.readRight_lists {n : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    {f : ℕ → List ℕ} {p q : ℕ → ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (hp : ∀ i < n, p i = perm[i]!)
    (hq : ∀ i < n, q i = inv[i]!) (h : Confirm (readRight n f u p q) 0 n) :
    rightCheck n ms u perm inv = true :=
  rightCheck_of_read hm hp hq (fun _ hi => Confirm.entry h hi)

/-- Aus der geprüften Funktionstabelle folgt das ursprüngliche Zertifikat für die
tabellierten Listen der Permutation und ihrer Inversen. -/
theorem Confirm.readRight_ok {n : ℕ} {ms : List (List ℕ)} {f : ℕ → List ℕ} {u : List ℕ}
    {p q : ℕ → ℕ}
    (hm : ∀ i < n, f i = ms[i]!) (h : Confirm (readRight n f u p q) 0 n) :
    rightCheck n ms u ((List.range n).map p) ((List.range n).map q) = true :=
  Confirm.readRight_lists hm
    (fun _ hi => (get_map_range p hi).symm)
    (fun _ hi => (get_map_range q hi).symm) h

/-- Die geprüfte Funktion `p` bildet die Indizes unterhalb von `n` in sich ab. -/
theorem Confirm.readRight_lt {n : ℕ} {f : ℕ → List ℕ} {u : List ℕ} {p q : ℕ → ℕ}
    (h : Confirm (readRight n f u p q) 0 n) {i : ℕ} (hi : i < n) : p i < n :=
  (readRight_iff.mp (Confirm.entry h hi)).1

/-- Die Funktion `q` ist auf den geprüften Indizes linksinvers zu `p`. -/
theorem Confirm.readRight_left_inv {n : ℕ} {f : ℕ → List ℕ} {u : List ℕ} {p q : ℕ → ℕ}
    (h : Confirm (readRight n f u p q) 0 n) {i : ℕ} (hi : i < n) : q (p i) = i :=
  (readRight_iff.mp (Confirm.entry h hi)).2.1

/-- Die Matrix an der Stelle `p i` ist das Produkt der Matrix `f i` mit `u`. -/
theorem Confirm.readRight_mul {n : ℕ} {f : ℕ → List ℕ} {u : List ℕ} {p q : ℕ → ℕ}
    (h : Confirm (readRight n f u p q) 0 n) {i : ℕ} (hi : i < n) :
    f (p i) = u.map (applyBits (f i)) :=
  (readRight_iff.mp (Confirm.entry h hi)).2.2

/-- Die geprüfte Funktion `p` ist auf den Indizes unterhalb von `n` injektiv. -/
theorem Confirm.readRight_inj {n : ℕ} {f : ℕ → List ℕ} {u : List ℕ} {p q : ℕ → ℕ}
    (h : Confirm (readRight n f u p q) 0 n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : p i = p j) : i = j :=
  (Confirm.readRight_left_inv h hi).symm.trans
    ((congrArg q e).trans (Confirm.readRight_left_inv h hj))

end Gruppen2048.PC.Plane
