module

public import Gruppen2048.PcSquaresFast

/-!
# Die Anzahl verschiedener Quadrate als Isomorphieinvariante

Ein gesetztes Bit an Position j zeigt an, dass j als Quadrat eines
Normalworts auftritt. Bei der Vereinigung zweier Intervalle zählt jedes
Quadrat nur einmal, auch wenn es mehrere verschiedene Wurzeln hat.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Bitmenge der Quadrate auf dem Intervall [lo, lo + 2^n). -/
def squaresBits (rs : Code) : ℕ → ℕ → ℕ
  | 0, lo => 1 <<< (Quick.fast rs lo lo)
  | n+1, lo => squaresBits rs n lo ||| squaresBits rs n (lo + 2 ^ n)

/-- Zahl der in der dargestellten Gruppe vorkommenden Quadrate. -/
def numSquares (rs : Code) : ℕ :=
  countWords rs (squaresBits rs rs.length 0).testBit

theorem squaresBits_iff (rs : Code) (n lo j : ℕ) :
    (squaresBits rs n lo).testBit j = true ↔
      ∃ i, lo ≤ i ∧ i < lo + 2 ^ n ∧ Quick.fast rs i i = j := by
  induction n generalizing lo with
  | zero =>
    rw [squaresBits, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, pow_zero]
    exact ⟨fun h => ⟨lo, le_rfl, Nat.lt_succ_self lo, h⟩, fun ⟨i,hl,hr,he⟩ =>
      (show i = lo by omega) ▸ he⟩
  | succ n ih =>
    rw [squaresBits, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨i,hl,hr,he⟩ | ⟨i,hl,hr,he⟩) <;> exact ⟨i, by omega, by omega, he⟩
    · rintro ⟨i,hl,hr,he⟩
      by_cases h : i < lo + 2 ^ n
      · exact Or.inl ⟨i,hl,h,he⟩
      · exact Or.inr ⟨i, by omega, by omega, he⟩

variable {G H : Type} [Group G] [Group H] {rs ss : Code} {xs : List G} {ys : List H}

theorem numSquares_card (hp : Presents rs xs) (hb : Bounded rs) :
    numSquares rs = Nat.card {g : G // ∃ y : G, y ^ 2 = g} := by
  apply hp.countWords_eq
  intro j hj
  rw [squaresBits_iff, Nat.zero_add]
  constructor
  · rintro ⟨i, -, hi, he⟩
    rw [Quick.fast_eq hp.rels hp.unique hb _ _ hi hi] at he
    exact ⟨word xs i, by rw [pow_two, ← hp.rels.word_mul, he]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := hp.bij.2 g
    change word xs i.val = g at hi
    refine ⟨i.val, Nat.zero_le _, i.isLt, ?_⟩
    rw [Quick.fast_eq hp.rels hp.unique hb _ _ i.isLt i.isLt]
    apply hp.unique (hb.mul_lt i.isLt i.isLt) hj
    rw [hp.rels.word_mul, hi, ← pow_two, hg]

theorem numSquares_eq (hp : Presents rs xs) (hq : Presents ss ys)
    (hb : Bounded rs) (hb' : Bounded ss) (e : G ≃* H) :
    numSquares rs = numSquares ss := by
  rw [numSquares_card hp hb, numSquares_card hq hb']
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv (fun g => ?_)
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (map_pow e y 2).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, e.injective (by rw [map_pow, e.apply_symm_apply]; exact hy)⟩

theorem numSquares_invariant : Invariant numSquares :=
  fun hp hq hb hb' e => numSquares_eq hp hq hb hb' e

end Gruppen2048.PC
