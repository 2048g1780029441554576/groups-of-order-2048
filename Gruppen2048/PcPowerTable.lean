module

public import Gruppen2048.PcLayerSquares
public import Gruppen2048.PcMarkQuick

/-!
# Tabellen von Quadraten und vierten Potenzen

Bei einer letzten Schicht mit drei Erzeugern und 256 vorhergehenden
Normalwörtern hat jede Tabellenposition die Vielfachheit acht.
-/

@[expose] public section

namespace Gruppen2048.PC

def powerSquare (rs : Code) (x : ℕ) := Quick.fast rs x x

def powerCheck (rs : Code) (q v : List ℕ) : Bool :=
  (rs.length == 11) && (List.range' 8 3).all (terminal rs) &&
  ((List.range 256).map (powerSquare rs) == q) && (q.map (powerSquare rs) == v)

variable {G : Type} [Group G] {rs : Code} {xs : List G} {q v : List ℕ}

theorem powerCheck_sound (hp : Presents rs xs) (hb : Bounded rs)
    (h : powerCheck rs q v = true) :
    rs.length = 8+3 ∧ (List.range' 8 3).all (terminal rs) = true ∧
    q.map (word xs) = (List.range 256).map (fun i => (word xs i)^2) ∧
    v.map (word xs) = (List.range 256).map (fun i => (word xs i)^4) ∧
    (∀ i ∈ q, i < 2 ^ rs.length) ∧ (∀ i ∈ v, i < 2 ^ rs.length) := by
  simp only [powerCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hl,ht⟩,rfl⟩,rfl⟩ := h
  have sqword (i : ℕ) (hi : i < 2 ^ rs.length) :
      word xs (powerSquare rs i) = (word xs i)^2 ∧ powerSquare rs i < 2 ^ rs.length := by
    rw [powerSquare,Quick.fast_eq hp.rels hp.unique hb _ _ hi hi,hp.rels.word_mul,sq]
    exact ⟨rfl,hb.mul_lt hi hi⟩
  have hi (i : ℕ) (hm : i ∈ List.range 256) : i < 2 ^ rs.length := by
    rw [hl]
    exact (List.mem_range.mp hm).trans (by decide)
  refine ⟨hl,ht,?_,?_,?_,?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun i h => (sqword i (hi i h)).1
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro i h
    obtain ⟨hs,hb'⟩ := sqword i (hi i h)
    simp only [Function.comp_apply,(sqword _ hb').1,hs,show (4 : ℕ) = 2*2 from rfl, pow_mul]
  · intro j h
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp h
    exact (sqword i (hi i hm)).2
  · intro j h
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (sqword _ (sqword a (hi a ha)).2).2

theorem powerCheck_one (hp : Presents rs xs) (hb : Bounded rs) (h : powerCheck rs q v = true) :
    Nat.card {x : G // x^2 = 1} = 8 * (q.filter (· == 0)).length := by
  classical
  obtain ⟨hl,ht,hq,_,hbound,_⟩ := powerCheck_sound hp hb h
  have hc := hp.square_count_general (n := 8) (k := 3) hb hl ht (fun x => x = 1)
  refine hc.trans ?_
  have hlen (l : List ℕ) :
      ((l.map (word xs)).filter (fun x => decide (x = 1))).length =
        (l.filter (fun i => decide (word xs i = 1))).length := by
    rw [List.filter_map, List.length_map]
    rfl
  have he := hlen q
  rw [hq,List.filter_map,List.length_map] at he
  refine congrArg (fun x : ℕ => 8 * x) ?_
  refine he.trans (congrArg List.length (List.filter_congr ?_))
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,beq_iff_eq]
  exact ⟨hp.eq_zero_of_word_eq_one (hbound i hi),fun hi => by rw [hi,word_zero]⟩

end Gruppen2048.PC
