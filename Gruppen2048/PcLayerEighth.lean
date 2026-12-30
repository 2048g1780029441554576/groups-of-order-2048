module

public import Gruppen2048.PcLayerSquares
public import Gruppen2048.PcSquaresFast

/-!
# Die drei möglichen achten Potenzen im Profil [2,2,3,4]

Für die achte Potenz wird dreimal quadriert. Bei einem zentralen Endstück
aus vier Involutionen reichen die ersten 128 Wörter. Die beiden ersten
Erzeuger bezeugen, dass beide nichttrivialen Werte auftreten.
-/

@[expose] public section

namespace Gruppen2048.PC

def Quick.eighth (rs : Code) (i : ℕ) : ℕ :=
  let a := fast rs i i
  let b := fast rs a a
  fast rs b b

def eighthCheck (rs : Code) : Bool :=
  Quick.eighth rs 1 == 512 && Quick.eighth rs 2 == 1024 &&
    (List.range 128).all fun i =>
      let v := Quick.eighth rs i
      v == 0 || v == 512 || v == 1024

variable {G : Type} [Group G] {rs : Code} {xs : List G}

theorem Quick.eighth_spec (hp : Presents rs xs) (hb : Bounded rs)
    (i : ℕ) (hi : i < 2 ^ rs.length) : word xs (eighth rs i) = word xs i ^ 8 := by
  have ha := hb.mul_lt hi hi
  have hb' := hb.mul_lt ha ha
  unfold eighth
  dsimp only
  rw [fast_eq hp.rels hp.unique hb _ _ hi hi,
    fast_eq hp.rels hp.unique hb _ _ ha ha,
    fast_eq hp.rels hp.unique hb _ _ hb' hb',
    hp.rels.word_mul, hp.rels.word_mul, hp.rels.word_mul,
    ← pow_two, ← pow_two, ← pow_two, ← pow_mul, ← pow_mul]

theorem eighthCheck_sound (hp : Presents rs xs) (hb : Bounded rs) (hlen : rs.length = 11)
    (hterm : ([7,8,9,10] : List ℕ).all (terminal rs) = true) (h : eighthCheck rs = true) :
    word xs 512 ≠ 1 ∧ word xs 1024 ≠ 1 ∧ word xs 512 ≠ word xs 1024 ∧
      word xs 512 * word xs 1024 = word xs 1024 * word xs 512 ∧
      (∀ t : G, (∃ x : G, x ^ 8 = t) ↔ t = 1 ∨ t = word xs 512 ∨ t = word xs 1024) := by
  have h₁ : 512 < 2 ^ rs.length := by rw [hlen]; decide
  have h₂ : 1024 < 2 ^ rs.length := by rw [hlen]; decide
  have hc : word xs 1024 ∈ Subgroup.center G :=
    ((hp.terminal_iff hb 10 (by omega)).mp (List.all_eq_true.mp hterm 10 (by decide))).2
  refine ⟨fun h => absurd (hp.eq_zero_of_word_eq_one h₁ h) (by decide),
    fun h => absurd (hp.eq_zero_of_word_eq_one h₂ h) (by decide),
    fun h => absurd (hp.unique h₁ h₂ h) (by decide), Subgroup.mem_center_iff.mp hc _,?_⟩
  simp only [eighthCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hw₁,hw₂⟩,hvals⟩ := h
  intro t
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,hi,he⟩ := hp.squares_cover hb hlen hterm x
    have hpow : x ^ 8 = word xs (Quick.eighth rs i) := by
      rw [Quick.eighth_spec hp hb i (by omega), show (8 : ℕ) = 2 * 4 from rfl, pow_mul, he,
        pow_mul]
    rw [hpow]
    rcases hvals i hi with (h0 | h1) | h2
    · exact Or.inl (by rw [h0, word_zero])
    · exact Or.inr (Or.inl (congrArg (word xs) h1))
    · exact Or.inr (Or.inr (congrArg (word xs) h2))
  · rintro (rfl | rfl | rfl)
    · exact ⟨1,one_pow _⟩
    · exact ⟨word xs 1, (Quick.eighth_spec hp hb 1 (by omega)).symm.trans
        (congrArg (word xs) hw₁)⟩
    · exact ⟨word xs 2, (Quick.eighth_spec hp hb 2 (by omega)).symm.trans
        (congrArg (word xs) hw₂)⟩

end Gruppen2048.PC
