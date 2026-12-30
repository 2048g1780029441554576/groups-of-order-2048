module

public import Gruppen2048.PcLayerReady

/-!
# Verschiebungen der beiden ersten Erzeuger um ein ganzes Endstück

Jeder einzelne Zug multipliziert einen der beiden ersten Erzeuger von links
mit einem Erzeuger des Endstücks. Ein Bitwort wird vom niedrigsten Bit aus
abgearbeitet. Damit steht am Ende das höchste ausgewählte Bit ganz links,
auch wenn die Elemente nicht miteinander kommutieren.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

def layerShifts (n k : ℕ) : Moves :=
  ((List.range k).map fun j => [1 + 2 ^ (n + j), 2] ++ (ident (n+k)).drop 2) ++
  ((List.range k).map fun j => [1, 2 + 2 ^ (n + j)] ++ (ident (n+k)).drop 2)

variable {G : Type} [Group G]

/-- Bei zwei gesetzten Bits steht der Erzeuger mit dem größeren Index links. -/
private theorem two_bits (xs : List G) {i j : ℕ} (hi : i < j) (hj : j < xs.length) :
    word xs (2 ^ i + 2 ^ j) = xs[j] * xs[i]'(by omega) := by
  have hp : (2 : ℕ) ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide) hi
  have len := List.length_take_of_le hj.le
  have split := word_append (xs.take j) (xs.drop j) (2 ^ i + 2 ^ j)
  rw [List.take_append_drop, len, Nat.shiftRight_eq_div_pow,
    Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hp] at split
  have low := word_mod (xs.take j) (2 ^ i + 2 ^ j)
  rw [len, Nat.add_mod_right, Nat.mod_eq_of_lt hp] at low
  have high : word (xs.drop j) 1 = xs[j] := by
    rw [show 1 = (2:ℕ)^0 from rfl, word_single _ 0 (by rw [List.length_drop]; omega),
      List.getElem_drop]
    rfl
  rw [split, high, ← low, word_single _ i (by omega), List.getElem_take]

private theorem ident_eq (xs : List G) {n : ℕ} (hl : xs.length = n) :
    (ident n).map (word xs) = xs := by
  rw [ident, List.map_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hl]
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, Function.comp_apply, word_single xs i h₂]

/-- Aus den einzelnen Linksmultiplikationen entstehen alle Bitwörter. -/
private theorem reach_word {gs : Moves} (f : G → List G) (zs : List G)
    (step : ∀ z ∈ zs, ∀ x, Reach gs (f x) (f (z * x))) (a : ℕ) (x : G) :
    Reach gs (f x) (f (word zs a * x)) := by
  induction zs generalizing a x with
  | nil => simp only [word, one_mul]; exact .refl
  | cons z zs ih =>
    rw [List.forall_mem_cons] at step
    rw [word]
    split
    · rw [mul_assoc]
      exact (step.1 x).trans (ih step.2 _ _)
    · exact ih step.2 _ _

private theorem reach_one {r k : ℕ} {zs : List G} (hl : zs.length = r+k)
    (x y z : G) (hz : z ∈ zs.drop r) :
    Reach (layerShifts (r+2) k) (x :: y :: zs) ((z*x) :: y :: zs) ∧
    Reach (layerShifts (r+2) k) (x :: y :: zs) (x :: (z*y) :: zs) := by
  obtain ⟨j,hj,hz'⟩ := List.mem_iff_getElem.mp hz
  have hjk : j < k := by rw [List.length_drop,hl] at hj; omega
  have hlen : (x :: y :: zs).length = r + 2 + k := by simp; omega
  have hj' : r + 2 + j < (x :: y :: zs).length := by omega
  have he : (x :: y :: zs)[r + 2 + j] = z := by
    refine (getElem_congr_idx (c := x :: y :: zs) (w := hj') (show r+2+j = r+j+2 by omega)).trans ?_
    rw [List.getElem_drop] at hz'
    exact hz'
  have ht : ((ident (r+2+k)).drop 2).map (word (x :: y :: zs)) = zs := by
    rw [List.map_drop, ident_eq _ hlen]
    rfl
  have h₀ : word (x :: y :: zs) 1 = x := word_single _ 0 (by omega)
  have h₁ : word (x :: y :: zs) 2 = y := word_single _ 1 (by omega)
  have ha : word (x :: y :: zs) (1 + 2 ^ (r+2+j)) = z*x := by
    have q := two_bits (x :: y :: zs) (i := 0) (by omega) hj'
    rw [he] at q
    exact q
  have hb : word (x :: y :: zs) (2 + 2 ^ (r+2+j)) = z*y := by
    have q := two_bits (x :: y :: zs) (i := 1) (by omega) hj'
    rw [he] at q
    exact q
  constructor
  · have hm : [1 + 2 ^ (r+2+j), 2] ++ (ident (r+2+k)).drop 2 ∈ layerShifts (r+2) k :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hjk,rfl⟩)
    simpa only [substW, List.map_append, List.map_cons, List.map_nil, ha, h₁, ht,
      List.cons_append, List.nil_append] using Reach.single (xs := x :: y :: zs) hm
  · have hm : [1, 2 + 2 ^ (r+2+j)] ++ (ident (r+2+k)).drop 2 ∈ layerShifts (r+2) k :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hjk,rfl⟩)
    simpa only [substW, List.map_append, List.map_cons, List.map_nil, h₀, hb, ht,
      List.cons_append, List.nil_append] using Reach.single (xs := x :: y :: zs) hm

theorem reach_layerShifts {xs ys : List G} {n k : ℕ} (hn : 2 ≤ n)
    (hl : xs.length = n + k) (hm : ys.length = n + k) (ht : xs.drop 2 = ys.drop 2)
    (h : ∀ i : Fin 2, ∃ a : ℕ, ys[i.val]'(by omega) =
      word (xs.drop n) a * xs[i.val]'(by omega)) :
    Reach (layerShifts n k) xs ys := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r + 2 := ⟨n-2,by omega⟩
  match xs, ys with
  | x :: y :: zs, u :: v :: ws =>
    change zs = ws at ht
    subst ws
    have hlen : zs.length = r+k := by simp only [List.length_cons] at hl; omega
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    change u = word (zs.drop r) a * x at ha
    change v = word (zs.drop r) b * y at hb
    refine Reach.trans (ys := u :: y :: zs) ?_ ?_
    · rw [ha]
      exact reach_word (fun t => t :: y :: zs) (zs.drop r)
        (fun z hz t => (reach_one hlen t y z hz).1) a x
    · rw [hb]
      exact reach_word (fun t => u :: t :: zs) (zs.drop r)
        (fun z hz t => (reach_one hlen u t z hz).2) b y
  | [], _ | [_], _ | _, [] | _, [_] => simp only [List.length_cons, List.length_nil] at hl hm; omega

end Gruppen2048.PC.Mark
