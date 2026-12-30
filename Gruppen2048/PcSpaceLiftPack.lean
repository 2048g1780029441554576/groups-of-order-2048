module

public import Gruppen2048.PcSpaceLiftColumn
public import Gruppen2048.PcSpaceJoinBits

/-! Größen und Inhalt der Bitspalten des Schnittsystems. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ} {p c t : List ℕ} {π : Vec d →ₗ[F] Vec 3}
    {g : BasisChange d} {b : BasisChange 3}

def ProjectionCols (π : Vec d →ₗ[F] Vec 3) (p : List ℕ) :=
  ∀ s : Fin d, p[s.val]! < 2 ^ 3 ∧ π (unit s) = unpack 3 p[s.val]!

theorem liftBlock_lo (hc : Encodes g c) (t : List ℕ) (j : Fin 3) (s : Fin d) (i : Fin 3) :
    ((if i.val = j.val then c[s.val]! else 0) ^^^
      (if (t[i.val]!).testBit j.val then 2^s.val else 0)) < 2^d := by
  have hs : s.val < c.length := hc.1.symm ▸ s.isLt
  have he : c[s.val]! < 2 ^ d := by
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hs] using
      hc.2.1 c[s.val] (List.getElem_mem hs)
  apply Nat.xor_lt_two_pow
  · split
    · exact he
    · exact Nat.two_pow_pos _
  · split
    · exact Nat.pow_lt_pow_right (by decide) s.isLt
    · exact Nat.two_pow_pos _

theorem liftBlock_lt (hp : ProjectionCols π p) (hc : Encodes g c) (t : List ℕ)
    (j : Fin 3) (s : Fin d) (i : Fin 3) :
    liftBlock d p c t j.val s.val i.val < 2^(d+3) := by
  apply joinBits_lt (liftBlock_lo hc t j s i)
  split
  · exact (hp s).1
  · decide

theorem liftBits_unpack (hp : ProjectionCols π p) (hc : Encodes g c) (ht : Encodes b t)
    (j : Fin 3) (s : Fin d) :
    unpack (outSize d) (liftBits d p c t j.val s.val) =
      joinOut (liftSystem π g b (liftUnit j s)) := by
  let y := liftSystem π g b (liftUnit j s)
  have he (i : Fin 3) :
      unpack (d+3) (liftBlock d p c t j.val s.val i.val) = joinVec (y.2 i) (y.1 i) := by
    unfold liftBlock y
    rw [unpack_joinBits (liftBlock_lo hc t j s i), block_lower π hc ht,
      block_upper (fun u => (hp u).2)]
  unfold liftBits outSize
  rw [unpack_threeBits (f := liftBlock d p c t j.val s.val) (liftBlock_lt hp hc t j s)]
  exact congrArg₂ joinVec (he 0) (congrArg₂ joinVec (he 1) (he 2))

theorem liftGoal_lt (d : ℕ) : liftGoal d < 2 ^ (outSize d) := by
  apply threeBits_lt
  intro i
  have h := joinBits_lt (n := d) (m := 3) (a := 0) (b := 2^i.val)
    (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by decide) i.isLt)
  simpa [joinBits] using h

theorem liftGoal_unpack (d : ℕ) :
    unpack (outSize d) (liftGoal d) = joinOut ((unit,0) : LiftOut d) := by
  let f := fun i : ℕ => joinBits d 0 (2^i)
  have h (i : Fin 3) : f i.val < 2 ^ (d+3) :=
    joinBits_lt (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by decide) i.isLt)
  have he (i : Fin 3) :
      unpack (d+3) (f i.val) = joinVec (0 : Vec d) (unit i) := by
    dsimp only [f]
    rw [unpack_joinBits (Nat.two_pow_pos d), unpack_zero, unpack_pow]
  have hw : liftGoal d = threeBits (d+3) f := by simp [liftGoal, threeBits, f, joinBits]
  unfold outSize
  rw [hw, unpack_threeBits h]
  exact congrArg₂ joinVec (he 0) (congrArg₂ joinVec (he 1) (he 2))

theorem liftList_mem (d : ℕ) (p c t : List ℕ) (x : ℕ) :
    x ∈ liftList d p c t ↔ ∃ (j : Fin 3) (s : Fin d), liftBits d p c t j.val s.val = x := by
  simp only [liftList, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨fun ⟨j,hj,s,hs,h⟩ => ⟨⟨j,hj⟩,⟨s,hs⟩,h⟩,
    fun ⟨j,s,h⟩ => ⟨j.val,j.isLt,s.val,s.isLt,h⟩⟩

theorem liftList_lt (hp : ProjectionCols π p) (hc : Encodes g c) (t : List ℕ) :
    ∀ x ∈ liftList d p c t, x < 2^(outSize d) := by
  intro x hx
  obtain ⟨j,s,rfl⟩ := (liftList_mem _ _ _ _ _).mp hx
  exact threeBits_lt (f := liftBlock d p c t j.val s.val) (liftBlock_lt hp hc t j s)

end Gruppen2048.Binary.Space
