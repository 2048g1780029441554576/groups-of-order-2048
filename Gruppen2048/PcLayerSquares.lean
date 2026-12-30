module

public import Gruppen2048.PcLayerReady
public import Gruppen2048.PcCenter

/-!
# Quadrate bei zentralem Endstück vom Exponenten zwei

Die letzten k Bits tragen zum Normalwort einen zentralen Faktor mit
Quadrat eins bei. Das Quadrat hängt deshalb nur von den ersten n Bits ab.
Bei elf Erzeugern und vier solchen Endbits genügen 128 Quadrate. Jede
Lösung einer Bedingung an das Quadrat zählt mit Vielfachheit 16.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G : Type} [Group G] {rs : Code} {xs : List G} {n k : ℕ}

/-- Die hohen Bits der Wortnummer haben keinen Einfluss auf das Quadrat. -/
theorem Presents.square_periodic (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    (a : ℕ) : word xs a ^ 2 = word xs (a % 2 ^ n) ^ 2 := by
  have hx : xs.length = n+k := hp.rels.length.trans hlen
  have hz : ∀ x ∈ xs.drop n, x ^ 2 = 1 ∧ x ∈ Subgroup.center G := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.length_drop] at hj
    have hm : n+j ∈ List.range' n k := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    have h' := (hp.terminal_iff hb (n+j) (by omega)).mp (List.all_eq_true.mp hterm _ hm)
    rw [word_single _ _ (by omega)] at h'
    rw [List.getElem_drop]
    exact h'
  have ht (i : ℕ) : word xs i ^ 2 = word (xs.take n) i ^ 2 := by
    have hsplit := word_append (xs.take n) (xs.drop n) i
    rw [List.take_append_drop] at hsplit
    obtain ⟨hs,hc⟩ := layer_word_central_sq _ hz (i >>> (xs.take n).length)
    have hcomm : Commute (word (xs.drop n) (i >>> (xs.take n).length)) (word (xs.take n) i) :=
      (Subgroup.mem_center_iff.mp hc _).symm
    rw [hsplit,hcomm.mul_pow,hs,one_mul]
  have hmod := word_mod (xs.take n) a
  rw [List.length_take_of_le (by omega : n ≤ xs.length)] at hmod
  rw [ht,ht (a % 2 ^ n),hmod]

theorem Presents.squares_cover_general (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    (x : G) : ∃ i < 2 ^ n, x ^ 2 = word xs i ^ 2 := by
  obtain ⟨a,rfl⟩ := hp.exists_word_eq x
  exact ⟨_,Nat.mod_lt a (Nat.two_pow_pos n),hp.square_periodic hb hlen hterm a⟩

theorem countRange_filter_length (f : ℕ → Bool) (n : ℕ) :
    countRange f n 0 = ((List.range (2 ^ n)).filter f).length := by
  rw [countRange_sum, ← List.toFinset_card_of_nodup (List.nodup_range.filter f),
    List.toFinset_filter, List.toFinset_range, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]
  cases f i <;> simp

/-- Beliebige entscheidbare Eigenschaften des Quadrats können in einem
einzigen Block der Wortnummern ausgezählt werden. -/
theorem Presents.square_count_general (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = n + k) (hterm : (List.range' n k).all (terminal rs) = true)
    (P : G → Prop) [DecidablePred P] :
    Nat.card {x : G // P (x ^ 2)} =
      2 ^ k * ((List.range (2 ^ n)).filter fun i => decide (P (word xs i ^ 2))).length := by
  let f := fun i => decide (P (word xs i ^ 2))
  have hper (i : ℕ) (_ : i < 2 ^ (n + k)) : f i = f (i % 2 ^ n) := by
    unfold f
    rw [hp.square_periodic hb hlen hterm i]
  rw [← hp.countWords_eq f (fun x => P (x ^ 2)) (fun _ _ => decide_eq_true_iff),
    countWords, hlen, countRange_periodic f n k hper, countRange_filter_length]

theorem Presents.squares_cover (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = 11) (hterm : ([7,8,9,10] : List ℕ).all (terminal rs) = true)
    (x : G) : ∃ i < 128, x ^ 2 = word xs i ^ 2 :=
  hp.squares_cover_general (n := 7) (k := 4) hb hlen hterm x

theorem Presents.square_count (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = 11) (hterm : ([7,8,9,10] : List ℕ).all (terminal rs) = true)
    (P : G → Prop) [DecidablePred P] :
    Nat.card {x : G // P (x ^ 2)} =
      16 * ((List.range 128).filter fun i => decide (P (word xs i ^ 2))).length :=
  hp.square_count_general (n := 7) (k := 4) hb hlen hterm P

end Gruppen2048.PC
