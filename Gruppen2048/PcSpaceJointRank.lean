module

public import Gruppen2048.PcSpaceJoinOut
public import Gruppen2048.PcSpaceJoinBits
public import Gruppen2048.PcSpaceSmall

/-!
# Gemeinsamer Rang zweier gestapelter linearer Abbildungen

Zwei lineare Abbildungen mit gleichem Definitionsbereich werden zu einer
einzigen Abbildung gestapelt. Ihr Kern ist der Durchschnitt der beiden Kerne.
Die Anzahl der gemeinsamen Nullstellen ergibt sich daher aus dem Bitrang der
zusammengesetzten Spalten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-! ## Bitrang rechteckiger Matrizen -/

/-- Der Bitrang der Spalten ist der Rang der zugehörigen linearen Abbildung,
auch bei verschiedenen Dimensionen von Quelle und Ziel. -/
theorem bitRank_range_rect {d e : ℕ} {cols : List ℕ} {f : Vec d →ₗ[F] Vec e}
    (hl : cols.length = d) (hc : ∀ x ∈ cols, x < 2 ^ e)
    (hu : ∀ i : Fin d, f (unit i) = unpack e (cols[i.val]!)) :
    bitRank cols = Module.finrank F (LinearMap.range f) := by
  rw [bitRank_eq e cols hc]
  suffices Submodule.span F {v | v ∈ cols.map (unpack e)} = LinearMap.range f by rw [this]
  apply le_antisymm
  · -- Jede Spalte ist das Bild eines Einheitsvektors.
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hd : i < d := by omega
    refine ⟨unit ⟨i, hd⟩, ?_⟩
    rw [hu]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · -- Jedes Bild ist eine Linearkombination der Spalten.
    rintro _ ⟨x, rfl⟩
    rw [← vec_units x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, hu]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    apply List.mem_map.mpr
    have hi : i.val < cols.length := by
      have h := i.isLt
      omega
    exact ⟨_, List.getElem_mem hi, by simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]⟩

/-! ## Nullvektoren beim Zusammenfügen -/

/-- Zwei Nullblöcke ergeben zusammen den Nullvektor. -/
theorem stackedJoin_zero {n m : ℕ} :
    joinVec (0 : Vec n) (0 : Vec m) = (0 : Vec (n + m)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact joinOutAux_left (0 : Vec n) (0 : Vec m) j
  · exact joinOutAux_right (0 : Vec n) (0 : Vec m) j

/-- Ein zusammengefügter Vektor verschwindet genau dann, wenn beide Blöcke
verschwinden. -/
theorem stackedJoin_eq_zero_iff {n m : ℕ} (a : Vec n) (b : Vec m) :
    joinVec a b = (0 : Vec (n + m)) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact joinOutAux_inj (h.trans stackedJoin_zero.symm)
  · rintro ⟨rfl, rfl⟩
    exact stackedJoin_zero

/-! ## Die gestapelte Abbildung -/

/-- Zwei lineare Abbildungen werden zu einer einzigen gestapelt. -/
noncomputable def stackedMap {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k) :
    Vec d →ₗ[F] Vec (e + k) where
  toFun x := joinVec (A x) (B x)
  map_add' x y := by
    change joinVec (A (x + y)) (B (x + y)) = joinVec (A x) (B x) + joinVec (A y) (B y)
    rw [A.map_add, B.map_add]
    exact joinOutAux_add (A x) (A y) (B x) (B y)
  map_smul' c x := by
    change joinVec (A (c • x)) (B (c • x)) = c • joinVec (A x) (B x)
    rw [A.map_smul, B.map_smul]
    exact joinOutAux_smul c (A x) (B x)

/-- Auswertung der gestapelten Abbildung. -/
theorem stackedMap_apply {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k)
    (x : Vec d) : stackedMap A B x = joinVec (A x) (B x) :=
  rfl

/-- Der Kern der gestapelten Abbildung ist der Durchschnitt beider Kerne. -/
theorem mem_stackedMap_ker {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k)
    (x : Vec d) : x ∈ LinearMap.ker (stackedMap A B) ↔ A x = 0 ∧ B x = 0 := by
  rw [LinearMap.mem_ker]
  exact stackedJoin_eq_zero_iff (A x) (B x)

/-- Die Anzahl der gemeinsamen Nullstellen ist durch die Kerndimension bestimmt. -/
theorem stacked_card_ker {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k) :
    singles (fun x => A x = 0 ∧ B x = 0) =
      2 ^ Module.finrank F (LinearMap.ker (stackedMap A B)) := by
  have he : Nat.card (LinearMap.ker (stackedMap A B)) =
      Nat.card {x : Vec d // A x = 0 ∧ B x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (mem_stackedMap_ker A B))
  have h : Nat.card (LinearMap.ker (stackedMap A B)) =
      Nat.card F ^ Module.finrank F (LinearMap.ker (stackedMap A B)) := by
    apply Module.natCard_eq_pow_finrank
  have h2 : Nat.card F = 2 := by
    apply Nat.card_zmod
  rw [h2] at h
  change Nat.card {x : Vec d // A x = 0 ∧ B x = 0} = _
  exact he.symm.trans h

/-! ## Rang und Anzahl -/

/-- Der Bitrang der zusammengesetzten Spalten ist der Rang der gestapelten
Abbildung. -/
theorem stacked_bitRank {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k)
    (a b : ℕ → ℕ)
    (ha : ∀ i : Fin d, a i.val < 2 ^ e ∧ A (unit i) = unpack e (a i.val))
    (hb : ∀ i : Fin d, b i.val < 2 ^ k ∧ B (unit i) = unpack k (b i.val)) :
    bitRank ((List.range d).map (fun i => joinBits e (a i) (b i))) =
      Module.finrank F (LinearMap.range (stackedMap A B)) := by
  refine bitRank_range_rect (f := stackedMap A B) ?_ ?_ ?_
  · simp
  · -- Alle zusammengesetzten Spalten passen in e + k Stellen.
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hd : i < d := List.mem_range.mp hi
    exact joinBits_lt (ha ⟨i, hd⟩).1 (hb ⟨i, hd⟩).1
  · -- Die Spalten sind die Bilder der Einheitsvektoren.
    intro i
    have hc : ((List.range d).map (fun i => joinBits e (a i) (b i)))[i.val]! =
        joinBits e (a i.val) (b i.val) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_map, List.getElem_range]
    rw [hc, unpack_joinBits (ha i).1, stackedMap_apply, (ha i).2, (hb i).2]

/-- Die Anzahl der gemeinsamen Nullstellen zweier linearer Abbildungen,
berechnet aus dem Bitrang der zusammengesetzten Spalten. -/
theorem stacked_count {d e k : ℕ} (A : Vec d →ₗ[F] Vec e) (B : Vec d →ₗ[F] Vec k)
    (a b : ℕ → ℕ)
    (ha : ∀ i : Fin d, a i.val < 2 ^ e ∧ A (unit i) = unpack e (a i.val))
    (hb : ∀ i : Fin d, b i.val < 2 ^ k ∧ B (unit i) = unpack k (b i.val)) :
    singles (fun x => A x = 0 ∧ B x = 0) =
      2 ^ (d - bitRank ((List.range d).map (fun i => joinBits e (a i) (b i)))) := by
  have hs := (stackedMap A B).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hs
  have hk : Module.finrank F (LinearMap.ker (stackedMap A B)) =
      d - Module.finrank F (LinearMap.range (stackedMap A B)) :=
    (Nat.sub_eq_of_eq_add (hs.symm.trans (Nat.add_comm _ _))).symm
  rw [stacked_card_ker A B, stacked_bitRank A B a b ha hb, hk]

end Gruppen2048.Binary.Space
