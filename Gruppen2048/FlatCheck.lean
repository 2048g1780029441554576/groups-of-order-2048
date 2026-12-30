module

public import Gruppen2048.FlatGrowth
public import Gruppen2048.PcSeparate

/-! Schnelle Zeugen, die den Fall schon an einem oder zwei Wörtern
erkennen. Der Test ist nur zusammen mit der positiven Prüfung beider
Alternativen als Klassifikator zugelassen. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC Chain

variable {G : Type} [Group G] [Finite G] {d e h : ℕ}

theorem tail_iff (hs : HasShape G (layers d e h)) :
    Tail G ↔ ¬Skip G 2 := by
  constructor
  · rintro ⟨_,_,_,x,hx,hn⟩ s
    exact hn (s x hx)
  · intro hn
    rw [Skip] at hn
    push Not at hn
    exact ⟨(layer_line hs le_rfl (by omega)).index,
      (layer_line hs (by decide : 2 ≤ 3) (by omega)).index,
      ⟨_,hs.series_eq_bot le_rfl⟩,hn⟩

theorem eighth (hs : HasShape G (layers d e h)) (hh : h ≤ 1) (s : Skip G 2) (x : G) :
    x ^ (2^3 : ℕ) = 1 := by
  have ht := s.first (layer_line hs le_rfl (by omega)) (layer_line hs (by decide) (by omega))
  have hz := s.later (by decide : 2 ≤ 3) _ (ht _ (show x^2 ∈ series G 1 from pow_mem_series x 1))
  rw [hs.series_eq_bot (by rw [layers_length];omega),Subgroup.mem_bot,← pow_mul,← pow_mul] at hz
  exact hz

def clashes (rs : Code) (x y : ℕ) : Bool :=
  let u := Quick.prod rs x x
  let v := Quick.prod rs y y
  decide (x < 2 ^ rs.length) && decide (y < 2 ^ rs.length) &&
    (Quick.prod rs u v != Quick.prod rs v u)

def survives (rs : Code) (x : ℕ) : Bool :=
  decide (x < 2 ^ rs.length) && Quick.powTwo rs 3 x != 0

/-- Nur eine Vorhersage. Die getrennten Zeugen in checked verifizieren sie. -/
def long (rs : Code) : Bool :=
  match rs[6]? with
  | none => false
  | some r => r.sq.testBit 0

def checked (rs : Code) : Bool :=
  if long rs then [3,1,6,5,2].any (survives rs) else clashes rs 1 3 || clashes rs 3 5

variable {rs : Code} {xs : List G}

omit [Finite G] in
theorem clashes_skip (hp : Presents rs xs) (hb : Bounded rs) (x y : ℕ)
    (hc : clashes rs x y = true) : ¬ Tail G := by
  intro t
  simp only [clashes,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
  obtain ⟨⟨hx,hy⟩,hne⟩ := hc
  have h := (t.commutative (pow_mem_series (word xs x) 1) (pow_mem_series (word xs y) 1)).eq
  change word xs x ^ 2 * word xs y ^ 2 = word xs y ^ 2 * word xs x ^ 2 at h
  rw [sq,sq,← hp.rels.word_mul,← hp.rels.word_mul,← hp.rels.word_mul,← hp.rels.word_mul] at h
  rw [Quick.prod_eq hb x x hx hx,Quick.prod_eq hb y y hy hy,
    Quick.prod_eq hb _ _ (hb.mul_lt hx hx) (hb.mul_lt hy hy),
    Quick.prod_eq hb _ _ (hb.mul_lt hy hy) (hb.mul_lt hx hx)] at hne
  exact hne (hp.unique (hb.mul_lt (hb.mul_lt hx hx) (hb.mul_lt hy hy))
    (hb.mul_lt (hb.mul_lt hy hy) (hb.mul_lt hx hx)) h)

theorem check_iff (hs : HasShape G (layers d e h)) (hh : h ≤ 1)
    (hp : Presents rs xs) (hb : Bounded rs) (hc : checked rs = true) :
    long rs = true ↔ ¬ Skip G 2 := by
  constructor
  · intro hl s
    rw [checked,ite_eq_left hl] at hc
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp hc
    simp only [survives,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hx
    obtain ⟨hl,he⟩ := Quick.powTwo_spec hp hb 3 x hx.1
    exact hx.2 (hp.eq_zero_of_word_eq_one hl (he.trans (eighth hs hh s _)))
  · intro hn
    have t := (tail_iff hs).mpr hn
    by_contra hl
    rw [checked,ite_eq_right hl,Bool.or_eq_true] at hc
    exact hc.elim (fun k => clashes_skip hp hb 1 3 k t) (fun k => clashes_skip hp hb 3 5 k t)

end Gruppen2048.Flat
