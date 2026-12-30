module

public import Gruppen2048.Equations
public import Gruppen2048.BitRank

/-! Quadratische Bitmatrizen über dem Zweierkörper in Spaltenreihenfolge. -/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ} {cols : List ℕ} {g : BasisChange d}

def Encodes (g : BasisChange d) (cols : List ℕ) : Prop :=
  cols.length = d ∧ (∀ x ∈ cols, x < 2 ^ d) ∧
  ∀ i : Fin d, g (unit i) = unpack d (cols[i.val]!)

def applyBits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, x => (if x.testBit 0 then c else 0) ^^^ applyBits cs (x >>> 1)

theorem applyBits_lt (h : ∀ x ∈ cols, x < 2 ^ d) (x : ℕ) : applyBits cols x < 2 ^ d := by
  induction cols generalizing x with
  | nil => exact Nat.two_pow_pos _
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := List.forall_mem_cons.mp h
    rw [applyBits]
    exact Nat.xor_lt_two_pow (by split <;> first | exact hc | exact Nat.two_pow_pos _) (ih hs _)

theorem vec_units (x : Vec d) : ∑ i, x i • unit i = x := by
  funext j
  simp [Finset.sum_apply, unit]

theorem unpack_applyBits {n : ℕ} (h : cols.length = n) (x : ℕ) :
    unpack d (applyBits cols x) = ∑ i : Fin n, unpack n x i • unpack d (cols[i.val]!) := by
  induction cols generalizing x n with
  | nil => subst n; simp [applyBits]
  | cons c cs ih =>
    subst n
    rw [applyBits, unpack_xor, ih (n := cs.length) rfl, List.length_cons, Fin.sum_univ_succ]
    congr 1
    · simp only [unpack, Fin.val_zero, List.getElem!_cons_zero]
      change unpack d (if x.testBit 0 then c else 0) = (if x.testBit 0 then (1 : F) else 0) • unpack d c
      split <;> simp only [one_smul, zero_smul, unpack_zero]
    · apply Finset.sum_congr rfl
      intro i _
      simp [unpack, Nat.testBit_shiftRight, Nat.add_comm]

theorem Encodes.apply (h : Encodes g cols) (x : ℕ) :
    unpack d (applyBits cols x) = g (unpack d x) := by
  rw [unpack_applyBits h.1, ← vec_units (unpack d x), map_sum]
  simp only [map_smul, h.2.2, vec_units]

def bitMap (d : ℕ) (cols : List ℕ) : Vec d →ₗ[F] Vec d where
  toFun x := ∑ i : Fin d, x i • unpack d (cols[i.val]!)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

theorem bitMap_unit (i : Fin d) : bitMap d cols (unit i) = unpack d (cols[i.val]!) := by
  simp [bitMap, unit]

theorem bitRank_range {f : Vec d →ₗ[F] Vec d}
    (hl : cols.length = d) (hc : ∀ x ∈ cols, x < 2 ^ d)
    (hu : ∀ i : Fin d, f (unit i) = unpack d (cols[i.val]!)) :
    bitRank cols = Module.finrank F (LinearMap.range f) := by
  rw [bitRank_eq d cols hc]
  suffices Submodule.span F {v | v ∈ cols.map (unpack d)} = LinearMap.range f by rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    refine ⟨unit ⟨i, hl ▸ hi⟩, ?_⟩
    rw [hu]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro _ ⟨x,rfl⟩
    rw [← vec_units x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, hu]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    apply List.mem_map.mpr
    have hi : i.val < cols.length := hl.symm ▸ i.isLt
    exact ⟨_,List.getElem_mem hi, by simp [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]⟩

abbrev GoodMatrix (d : ℕ) (cols : List ℕ) : Prop :=
  cols.length = d ∧ (∀ x ∈ cols, x < 2 ^ d) ∧ bitRank cols = d

theorem exists_basis (h : GoodMatrix d cols) : ∃ g : BasisChange d, Encodes g cols := by
  have hr := bitRank_range (f := bitMap d cols) h.1 h.2.1 bitMap_unit
  have he : LinearMap.range (bitMap d cols) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hr, h.2.2, Module.finrank_pi, Fintype.card_fin]
  have hs := LinearMap.range_eq_top.mp he
  have hb : Function.Bijective (bitMap d cols) := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  exact ⟨LinearEquiv.ofBijective (bitMap d cols) hb, h.1, h.2.1, bitMap_unit⟩

def CentralBounds (d : ℕ) (ms : List (List ℕ)) (ws : List ℕ) : Prop :=
  ∀ p ∈ ms.zip ws, ∀ g : BasisChange d, Encodes g p.1 →
    p.2 * Nat.card (Subgroup.centralizer {g}) ≤ frames d d

end Gruppen2048.Binary
