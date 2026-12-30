module

public import Gruppen2048.PcLayerBuild
public import Gruppen2048.PcTwoWords
public import Gruppen2048.PcSeparateWords

/-!
# Zwei Projektionen als Konsistenznachweis

Die beiden Koordinatenprojektionen einer Schicht der Breite zwei trennen
alle Normalwörter. Die für den Vergleich der Schichten ohnehin benötigten
Relationstests liefern damit schon die Konsistenz des neuen Codes.
-/

@[expose] public section

namespace Gruppen2048.PC.Twin

def test (rs ss : Code) (a : ℕ) (q : List ℕ) :=
  q.all (fun n => decide (n < 2 ^ (rs.length + 1))) &&
    checks (Quick.fast (liftCode rs a)) ss q

variable {rs ss : Code} {a b : ℕ} {q : List ℕ}

theorem test_map (hb : Bounded rs) (hn : a ∈ normalBits rs)
    (ht : test rs ss a q = true) :
    ∃ (H : Type) (_ : Group H) (xs : List H) (z : H),
      Presents (liftCode rs a) (xs ++ [z]) ∧ Relations ss (q.map (word (xs ++ [z]))) := by
  obtain ⟨H,_,ys,hy⟩ := normal_sound hb hn
  obtain ⟨xs,z,hp⟩ := split_lift (G := H) (rs := rs) (b := a) ⟨ys,hy⟩
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hlt : ∀ i ∈ q, i < 2 ^ (liftCode rs a).length := by
    simpa only [liftCode_length] using ht.1
  have hm := ht.2
  rw [checks_fast hp (liftCode_bounded hb a) ss q hlt] at hm
  exact ⟨H,_,xs,z,hp,hp.rels.of_isMap hm⟩

def first (n : ℕ) := Mark.ident n ++ [2^n,0]
def second (n : ℕ) := Mark.ident n ++ [0,2^n]

theorem partial_id {G : Type} [Group G] {xs : List G} {z : G}
    (hp : Presents (liftCode rs a) (xs ++ [z])) :
    (Mark.ident rs.length).map (word (xs ++ [z])) = xs := by
  have hl := hp.two_words_length
  apply List.ext_getElem
  · simp [Mark.ident,hl]
  intro i h1 h2
  simp only [Mark.ident,List.getElem_map,List.getElem_range]
  rw [word_single _ _ (by simp; omega),List.getElem_append_left h2]

theorem consistent (hb : Bounded rs) (hs : Bounded ss) (hl : ss.length = rs.length + 2)
    (ha : a ∈ normalBits rs) (hc : b ∈ normalBits rs)
    (hx : test rs ss a (first rs.length) = true)
    (hy : test rs ss b (second rs.length) = true) : ok ss = true := by
  obtain ⟨G,_,xs,z,hp,hr⟩ := test_map hb ha hx
  obtain ⟨H,_,ys,t,hq,hu⟩ := test_map hb hc hy
  rw [first,List.map_append,partial_id hp,List.map_cons,List.map_singleton,word_zero,
    ← hp.two_words_length,Extension.append_last] at hr
  rw [second,List.map_append,partial_id hq,List.map_cons,List.map_singleton,word_zero,
    ← hq.two_words_length,Extension.append_last] at hu
  apply ok_of_word_separation hs
  intro i j hi hj hne
  rw [hl] at hi hj
  by_cases h : word (xs ++ [z,1]) i = word (xs ++ [z,1]) j
  · exact ⟨H,_,_,hu,fun h' => hne (two_words_eq hp hq hi hj h h')⟩
  · exact ⟨G,_,_,hr,h⟩

def verify (rs ss : Code) (vs : List ℕ) (a b : ℕ) (ps : List (ℕ × List ℕ)) : Bool :=
  let proj := Mark.ident rs.length ++ List.replicate 2 0
  within ss && (ss.length == rs.length + 2) && isMap ss rs proj &&
    vs.contains a && vs.contains b &&
    test rs ss a (first rs.length) && test rs ss b (second rs.length) &&
    (combos [a,b]).tail.all fun x =>
      vs.contains x && ps.any fun p =>
        p.1 == x && p.2.all (fun n => decide (n < 2 ^ (rs.length + 1))) &&
        p.2.map (· % 2 ^ rs.length) == proj &&
        checks (Quick.fast (liftCode rs x)) ss p.2

theorem row {t : Code → ℕ → Bool} {vs : List ℕ} {ps : List (ℕ × List ℕ)}
    (hb : Bounded rs) (hv : viable rs t = vs) (h : verify rs ss vs a b ps = true) :
    LayerRow t 2 rs [a,b] ss := by
  subst vs
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    viable,List.mem_filter,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,hl⟩,hm⟩,ha⟩,hc⟩,hx⟩,hy⟩,hq⟩ := h
  have ho := consistent hb ((within_iff _).mp hw) hl ha.1 hc.1 hx hy
  refine LayerRow.of_check (ps := ps) hb rfl (List.all_eq_true.mpr fun x h => (hq x h).1.2) ?_
  simp only [showCheck,List.length_cons,List.length_nil,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,List.all_eq_true]
  exact ⟨⟨⟨⟨hw,ho⟩,hl⟩,hm⟩,fun x h => ⟨(hq x h).1.1,(hq x h).2⟩⟩

end Gruppen2048.PC.Twin
