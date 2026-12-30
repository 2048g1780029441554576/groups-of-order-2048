module

public import Gruppen2048.PcSpaceFreeTriple
public import Gruppen2048.PcSpaceSystems4
public import Gruppen2048.PcSpaceAxisCheck
public import Gruppen2048.PcVectorCover

/-!
Der Urbildraum von K ist unter dem Basiswechsel b invariant. Jeder seiner
Vektoren erzeugt daher auch alle Linearkombinationen seiner b-Bahn.
Es reicht, für jeden von null verschiedenen Vektor eine solche Kombination
aus einer kurzen Liste von Testvektoren zu finden.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d k : ℕ} {cols targets : List ℕ}

/-- Auswertung eines Polynoms im Basiswechsel an einem gepackten Vektor. -/
def orbitPoly (cols : List ℕ) (x : ℕ) : List Bool → ℕ
  | [] => 0
  | a::as => (if a then x else 0) ^^^ applyBits cols (orbitPoly cols x as)

/-- Der Eintrag an Stelle i enthält das Polynom für i. -/
def detects (k : ℕ) (cols targets : List ℕ) (ps : List (List Bool)) : Bool :=
  targets.all (fun j => decide (0 < j ∧ j < 2 ^ k)) &&
    (List.range (2 ^ k)).all (fun i =>
      i == 0 || targets.contains (orbitPoly cols i ps[i]!))

theorem avoids_of_detection {K : Plane d} {g : BasisChange d} {b : BasisChange k}
    {f : Columns d k} {ps : List (List Bool)}
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K)
    (hb : Encodes b cols) (hw : detects k cols targets ps = true)
    (hf : f ∈ (difference g b).ker) :
    Avoids K f ↔ ∀ i ∈ targets, f (unpack k i) ∉ K := by
  obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp hw
  constructor
  · intro h i hi hm
    have hh : 0 < i ∧ i < 2 ^ k := of_decide_eq_true (List.all_eq_true.mp hl _ hi)
    have he := unpack_inj_bounded hh.2 (Nat.two_pow_pos k)
      ((h _ hm).trans (unpack_zero k).symm)
    exact (Nat.ne_of_gt hh.1) he
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := Gruppen2048.PC.Plane.exists_unpack_lt x
    have he := List.all_eq_true.mp ht i (List.mem_range.mpr hi)
    rcases Bool.or_eq_true_iff.mp he with hz | hn
    · rw [beq_iff_eq.mp hz,unpack_zero]
    apply False.elim
    apply h _ (List.contains_iff_mem.mp hn)
    suffices ∀ p : List Bool, f (unpack k (orbitPoly cols i p)) ∈ K from this _
    intro p
    induction p with
    | nil => simp [orbitPoly]
    | cons a as ih =>
      rw [orbitPoly,unpack_xor,map_add,hb.apply,← (mem_difference_ker g b f).mp hf]
      exact K.add_mem (by cases a <;> simp [hx]) ((hp _).mp ih)

theorem freeTerm_quad_of_detection {K : Plane d} {g : BasisChange d} {b : BasisChange 4}
    {ps : List (List Bool)}
    (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K)
    (hb : Encodes b cols) (hw : detects 4 cols targets ps = true)
    (A S : Vec d → Vec d → Vec d → Vec d → Prop)
    (hA : ∀ v : Fin 4 → Vec d,
      (∀ i ∈ targets, ofColumns v (unpack 4 i) ∉ K) ↔ A (v 0) (v 1) (v 2) (v 3))
    (hS : ∀ v : Fin 4 → Vec d,
      (∀ i, g (v i) = ∑ j, (b (unit i)) j • v j) ↔ S (v 0) (v 1) (v 2) (v 3)) :
    freeTerm K g b = quads (fun x y z w => A x y z w ∧ S x y z w) := by
  rw [freeTerm_coords]
  refine Eq.trans ?_ (quad_card (fun x y z w => A x y z w ∧ S x y z w))
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun v => ?_)
  rw [← hA v, ← hS v]
  constructor
  · rintro ⟨ha,hs⟩
    exact ⟨(avoids_of_detection hp hb hw
      ((mem_difference_ker_iff g b (ofColumns v)).mpr (by simpa only [ofColumns_unit] using hs))).mp ha,hs⟩
  · rintro ⟨ha,hs⟩
    exact ⟨(avoids_of_detection hp hb hw
      ((mem_difference_ker_iff g b (ofColumns v)).mpr (by simpa only [ofColumns_unit] using hs))).mpr ha,hs⟩

end Gruppen2048.Binary.Space
