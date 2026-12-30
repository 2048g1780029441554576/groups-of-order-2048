module

public import Gruppen2048.LayerOrbShears

/-! Jeder Abschnitt umfasst alle Zeilen mit demselben Paar von
Diagonalblöcken. Die Indizes der Urbilder bilden eine Permutation der
Stichprobe, die Zeilenlängen liefern den verbleibenden Gewichtsfaktor. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Support Third.Pairing

structure Chunk where
  pair : PairInfo
  ws : Mat
  rows : List (ℕ × List Move)

def Chunk.srcs (u : Chunk) := u.rows.flatMap fun p => p.2.map Move.src

abbrev AllOnce (m : ℕ) (xs : List ℕ) :=
  distinct m 0 xs = true ∧ xs.length = m ∧ ∀ x ∈ xs, x < m

theorem once_sum {m : ℕ} {xs : List ℕ} (h : AllOnce m xs) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = (xs.map f).sum := by
  have hn := (distinct_ok _ _ _ h.1).1
  have he : xs.toFinset = (List.range m).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => List.mem_toFinset.mpr
      (List.mem_range.mpr (h.2.2 x (List.mem_toFinset.mp hx)))) ?_
    rw [List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup List.nodup_range,
      List.length_range,h.2.1]
  have hp : xs.Perm (List.range m) := (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
    fun i => by rw [← List.mem_toFinset,he,List.mem_toFinset]
  exact (hp.symm.map f).sum_eq

abbrev Chunk.Valid (r n : ℕ) (us : List Mat) (u : Chunk) :=
  GoodMatrix r u.pair.1 ∧ GoodMatrix n u.pair.2.1 ∧ u.ws.length ≤ r*n ∧
  boundedRank (r*n) (u.ws ++ shiftWords r n u.pair.1 u.pair.2.1) = r*n ∧
  AllOnce (2^u.ws.length) u.srcs ∧
  ∀ y ∈ u.rows, ∀ m ∈ y.2, m.Valid r n us u.pair.1 u.pair.2.1 u.ws y.1

abbrev Line := Mat × ℕ
def Chunk.lines (r n : ℕ) (u : Chunk) : List Line :=
  u.rows.map fun p => (Three.columns r n u.pair.1 u.pair.2.1 p.1,
    u.pair.2.2 * (2^(r*n-u.ws.length) * p.2.length))

noncomputable def value {d : ℕ} (f : First d → ℕ) (p : Line) := p.2 * f (mat d p.1)

variable {r n : ℕ} {us : List Mat} {H : Subgroup (First (r+n))} [Finite H]
    {f : First (r+n) → ℕ}

omit [Finite H] in
theorem Chunk.sum (h : Front (r := r) (n := n) H us) (hf : Invariant H f)
    (hu : ∀ u ∈ us, GoodMatrix r u) {u : Chunk} (hv : u.Valid r n us) :
    u.pair.2.2 * subtotal f (mat r u.pair.1) (mat n u.pair.2.1) =
      ((u.lines r n).map (value f)).sum := by
  obtain ⟨ha,hc,hl,hr,ho,hm⟩ := hv
  rw [lower_average h hf ha hc hl hr,once_sum ho,srcs,List.map_flatMap,flat_sum,lines,List.map_map]
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  have he := Three.columns_ok (enc ha) (enc hc) p.1
  let g (i : ℕ) := f (block (Three.coords r n) (mat r u.pair.1)
    (mat n u.pair.2.1) (lowerOf r n (applyBits u.ws i)))
  have heq : p.2.map (g ∘ Move.src) =
      p.2.map (fun _ => f (mat (r+n) (Three.columns r n u.pair.1 u.pair.2.1 p.1))) := by
    apply List.map_congr_left
    intro x hx
    rw [mat,pick_eq he]
    exact Move.eq h hf hu ha hc (hm p hp x hx)
  rw [List.map_map]
  dsimp only [Function.comp_apply,value]
  simp only [g] at heq
  rw [heq]
  simp [mul_assoc]

theorem chunks_sum {bs cs : List Batch} {xs : List Chunk}
    (h : Front (r := r) (n := n) H (members bs)) (ha : Top r bs)
    (hc : Bottom n cs) (hf : Invariant H f)
    (he : xs.map Chunk.pair = grid bs cs)
    (hv : ∀ u ∈ xs, u.Valid r n (members bs)) :
    total H f = ((xs.flatMap (Chunk.lines r n)).map (value f)).sum := by
  rw [grid_sum h ha hc f hf,← he,List.map_map,List.map_flatMap,flat_sum]
  exact congrArg List.sum (List.map_congr_left fun u hu => Chunk.sum h hf ha.good (hv u hu))

theorem formula_of_lines {m : ℕ} (p : Fin m → H) (w : Fin m → ℕ) (cols : Fin m → Mat)
    (hp : ∀ i, (p i).val = mat (r+n) (cols i))
    {bs cs : List Batch} {xs : List Chunk}
    (h : Front (r := r) (n := n) H (members bs)) (ha : Top r bs)
    (hc : Bottom n cs) (he : xs.map Chunk.pair = grid bs cs)
    (hv : ∀ u ∈ xs, u.Valid r n (members bs))
    (hl : xs.flatMap (Chunk.lines r n) = List.ofFn (fun j => (cols j,w j))) :
    Formula p w := by
  intro f hf
  rw [chunks_sum h ha hc hf he hv,hl,List.map_ofFn,List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp]
  rfl

#print axioms formula_of_lines

end Gruppen2048.Binary.Fourth.Layer.Orb
