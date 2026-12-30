module

public import Gruppen2048.PcLayerSquares

/-!
# Gleiche Werte zweier Potenztabellen

Bei einem zentralen Endstück vom Exponenten zwei reicht ein Eintrag pro
Restklasse. Für einen gemeinsamen Wert multiplizieren sich die beiden
Häufigkeiten. Die Summe läuft nur über die verschiedenen Werte der
zweiten Liste, die bei höheren Potenzen meist besonders kurz ist.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Anzahl gleicher Einträge in zwei Tabellen, mit Vielfachheiten. -/
def pairCount (q v : List ℕ) : ℕ :=
  (v.eraseDups.map (fun a => q.count a * v.count a)).sum

/-- Zerlegung der Lösungspaare nach dem gemeinsamen Funktionswert. -/
theorem card_equal_pairs {A B C : Type} [Finite A] [Finite B] [Fintype C]
    (f : A → C) (g : B → C) :
    Nat.card {p : A × B // f p.1 = g p.2} =
      ∑ z : C, Nat.card {x : A // f x = z} * Nat.card {y : B // g y = z} := by
  let e : {p : A × B // f p.1 = g p.2} ≃
      Σ z : C, {x : A // f x = z} × {y : B // g y = z} :=
    { toFun := fun p => ⟨f p.val.1, ⟨p.val.1,rfl⟩, ⟨p.val.2,p.property.symm⟩⟩
      invFun := fun p => ⟨(p.2.1.val,p.2.2.val), p.2.1.property.trans p.2.2.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,⟨x,hx⟩,⟨y,hy⟩⟩
        subst z
        rfl }
  rw [Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => Nat.card_prod _ _

variable {G : Type} [Group G] {rs : Code} {xs : List G} {n k : ℕ} {q v : List ℕ}

/-- Jeder Eintrag einer Funktion des Quadrats zählt für alle Endstücke. -/
theorem Presents.square_frequency [DecidableEq G] (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    (f : G → G)
    (hq : q.map (word xs) = (List.range (2 ^ n)).map (fun i => f (word xs i ^ 2)))
    (z : G) : Nat.card {x : G // f (x ^ 2) = z} = 2 ^ k * (q.map (word xs)).count z := by
  rw [hp.square_count_general hb hlen hterm (fun x => f x = z), hq,
    List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

private theorem word_frequency [DecidableEq G] (hp : Presents rs xs)
    (hq : ∀ i ∈ q, i < 2 ^ rs.length) {a : ℕ} (ha : a < 2 ^ rs.length) :
    (q.map (word xs)).count (word xs a) = q.count a := by
  rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
  apply List.countP_congr
  intro i hi
  simp only [Function.comp_apply,beq_iff_eq]
  exact ⟨hp.unique (hq i hi) ha,congrArg (word xs)⟩

/-- Für gültige Normalwörter kann der gemeinsame Wert anhand seiner
Wortnummer statt anhand des Gruppenelements gezählt werden. -/
theorem Presents.pairCount_eq [Fintype G] [DecidableEq G] (hp : Presents rs xs)
    (hq : ∀ i ∈ q, i < 2 ^ rs.length) (hv : ∀ i ∈ v, i < 2 ^ rs.length) :
    pairCount q v = ∑ z : G, (q.map (word xs)).count z * (v.map (word xs)).count z := by
  let s := v.eraseDups.toFinset
  have hs (a : ℕ) : a ∈ s ↔ a ∈ v := by rw [List.mem_toFinset,List.mem_eraseDups]
  have hl (a : ℕ) (ha : a ∈ s) := hv a ((hs a).mp ha)
  have hi : Set.InjOn (word xs) ↑s := by
    intro a ha b hb
    exact hp.unique (hl a ha) (hl b hb)
  rw [pairCount,← List.sum_toFinset _ List.nodup_eraseDups]
  rw [← Finset.sum_subset (Finset.subset_univ (s.image (word xs))) (by
    intro z _ hz
    have hn : z ∉ v.map (word xs) := by
      intro hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact hz (Finset.mem_image.mpr ⟨a,(hs a).mpr ha,rfl⟩)
    rw [List.count_eq_zero_of_not_mem hn,mul_zero]), Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro a ha
  rw [word_frequency hp hq (hl a ha),word_frequency hp hv (hl a ha)]

/-- Beliebige Funktionen der Quadrate auf beiden Seiten. -/
theorem Presents.pair_count_on_squares (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    (f g : G → G)
    (hq : q.map (word xs) = (List.range (2 ^ n)).map (fun i => f (word xs i ^ 2)))
    (hv : v.map (word xs) = (List.range (2 ^ n)).map (fun i => g (word xs i ^ 2)))
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) (hv' : ∀ i ∈ v, i < 2 ^ rs.length) :
    Nat.card {p : G × G // f (p.1 ^ 2) = g (p.2 ^ 2)} = (2 ^ k * 2 ^ k) * pairCount q v := by
  classical
  have : Finite G := hp.finite
  let : Fintype G := Fintype.ofFinite G
  rw [card_equal_pairs (fun x : G => f (x ^ 2)) (fun y : G => g (y ^ 2)),
    hp.pairCount_eq hq' hv',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hp.square_frequency hb hlen hterm f hq z,hp.square_frequency hb hlen hterm g hv z,
    mul_mul_mul_comm]

/-- Speziell für Gleichheit eines Quadrats und einer geraden Potenz. -/
theorem Presents.pair_count_general (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    {m : ℕ} (hq : q.map (word xs) = (List.range (2 ^ n)).map (fun i => (word xs i) ^ 2))
    (hv : v.map (word xs) = (List.range (2 ^ n)).map (fun i => (word xs i) ^ (2 * m)))
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) (hv' : ∀ i ∈ v, i < 2 ^ rs.length) :
    Nat.card {p : G × G // p.1 ^ 2 = p.2 ^ (2 * m)} = (2 ^ k * 2 ^ k) * pairCount q v := by
  simp only [pow_mul] at hv ⊢
  exact hp.pair_count_on_squares hb hlen hterm id (fun x => x ^ m) hq hv hq' hv'

/-- Für 256 Ausgangswörter und drei Endbits zählt jedes Paar 64-mal. -/
theorem Presents.pair_count (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = 8 + 3) (hterm : (List.range' 8 3).all (terminal rs) = true)
    {m : ℕ} (hq : q.map (word xs) = (List.range 256).map (fun i => (word xs i) ^ 2))
    (hv : v.map (word xs) = (List.range 256).map (fun i => (word xs i) ^ (2 * m)))
    (hq' : ∀ i ∈ q, i < 2 ^ rs.length) (hv' : ∀ i ∈ v, i < 2 ^ rs.length) :
    Nat.card {p : G × G // p.1 ^ 2 = p.2 ^ (2 * m)} = 64 * pairCount q v :=
  hp.pair_count_general hb hlen hterm hq hv hq' hv'

end Gruppen2048.PC
