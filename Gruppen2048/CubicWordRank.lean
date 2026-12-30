module

public import Gruppen2048.CubicBlockBits

/-! Der Rang einer Liste gepackter Spalten wird auf ihre angegebene
Bitbreite beschränkt. Der Rang bleibt beim injektiven Kodieren erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing

variable {V : Type} [AddCommGroup V] [Module F V] {k m : ℕ}

theorem values_append (n : ℕ) (xs ys : List ℕ) :
    values n (xs ++ ys) = values n xs ∪ values n ys := by
  ext v
  change (∃ x ∈ xs ++ ys, unpack n x = v) ↔
    (∃ x ∈ xs, unpack n x = v) ∨ ∃ x ∈ ys, unpack n x = v
  simp only [List.mem_append,or_and_right,exists_or]

def boundedRank (n : ℕ) (xs : List ℕ) : ℕ :=
  bitRank (xs.map fun x => x % 2^n)

theorem mod_unpacked (n x : ℕ) : unpack n (x % 2^n) = unpack n x := by
  funext i
  simp only [unpack,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]

theorem boundedRank_eq (n : ℕ) (xs : List ℕ) :
    boundedRank n xs = Module.finrank F (Submodule.span F (values n xs)) := by
  have h : ∀ a ∈ xs.map (fun x => x % 2^n), a < 2 ^ n := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have he : {v | v ∈ (xs.map (fun x => x % 2^n)).map (unpack n)} = values n xs := by
    ext v
    simp only [List.map_map,Function.comp_def,mod_unpacked,Set.mem_ofPred,values,List.mem_map]
  rw [boundedRank,bitRank_eq n _ h,he]

theorem flatten_rank (C : V ≃ₗ[F] Vec m) (S : Submodule F (Blocks k V)) :
    Module.finrank F (S.map (flatten C k)) = Module.finrank F S := by
  have hinj : Function.Injective ((flatten C k).comp S.subtype) :=
    (flatten_injective C k).comp Subtype.val_injective
  have hh : S.map (flatten C k) = LinearMap.range ((flatten C k).comp S.subtype) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [hh,LinearMap.finrank_range_of_inj hinj]

theorem rawWords_mem (m k : ℕ) (fs as : List ℕ) (x y : ℕ) :
    y ∈ rawWords m k fs as x ↔ ∃ (i : Fin k) (p : Fin m),
      rawWord m fs i.val p.val (sourceWord k m as x i.val) = y := by
  simp only [rawWords,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,p,hp,h⟩
    exact ⟨⟨i,hi⟩,⟨p,hp⟩,h⟩
  · rintro ⟨i,p,h⟩
    exact ⟨i.val,i.isLt,p.val,p.isLt,h⟩

end Gruppen2048.Binary.Third.Pairing
