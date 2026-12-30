module

public import Gruppen2048.LayerAlt

/-! Die Relationen der Erzeuger von H genügen zum Spalten einer Erweiterung.
Das Wort darf in einer beliebigen festen Reihenfolge gebildet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

namespace Presentation

variable {d e : ℕ} {s : Family d e} {G : Type} [Monoid G]

structure Lifts (π : G →* Twist s) where
  w : Vec e → G
  x : Fin d → G
  downW : ∀ a, π (w a) = firstFactor s a
  downX : ∀ i, π (x i) = genH s i
  add : ∀ a b, w (a+b) = w a * w b
  zero : w 0 = 1
  comm : ∀ i a, x i * w a = w a * x i
  sq : ∀ i, ∃ a, x i * x i = w a
  swap : ∀ i j, ∃ a, x i * x j = w a * (x j * x i)

namespace Lifts

variable {π : G →* Twist s} (r : Lifts π)

def letter (i : Fin d) (c : F) := if c = 0 then (1 : G) else r.x i

def word (v : Vec d) : List (Fin d) → G
  | [] => 1
  | i::l => r.letter i (v i) * word v l

theorem letter_comm (i : Fin d) (c : F) (w : Vec e) :
    r.letter i c * r.w w = r.w w * r.letter i c := by
  unfold letter
  split
  · rw [mul_one,one_mul]
  · exact r.comm _ _

theorem word_comm (v : Vec d) (l : List (Fin d)) (w : Vec e) :
    r.word v l * r.w w = r.w w * r.word v l := by
  induction l with
  | nil => simp [word]
  | cons i l ih => rw [word,mul_assoc,ih,← mul_assoc,r.letter_comm,mul_assoc]

theorem slide (v : Vec d) (l : List (Fin d)) (j : Fin d) (c : F) :
    ∃ a, r.word v l * r.letter j c = r.w a * (r.letter j c * r.word v l) := by
  by_cases hc : c = 0
  · exact ⟨0,by simp [letter,hc,r.zero]⟩
  rw [letter,if_neg hc]
  induction l with
  | nil => exact ⟨0,by simp [word,r.zero]⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih
    rw [word]
    by_cases h : v i = 0
    · simp only [letter,h,ite_true,one_mul]; exact ⟨a,ha⟩
    obtain ⟨b,hb⟩ := r.swap i j
    refine ⟨a+b,?_⟩
    rw [letter,if_neg h,mul_assoc,ha,← mul_assoc,r.comm,mul_assoc,
      ← mul_assoc (r.x i),hb,r.add]
    simp only [mul_assoc]

theorem double (i : Fin d) (c b : F) :
    ∃ a, r.letter i c * r.letter i b = r.w a * r.letter i (c+b) := by
  rcases scalar_cases c with rfl|rfl
  · exact ⟨0,by simp [letter,r.zero]⟩
  rcases scalar_cases b with rfl|rfl
  · exact ⟨0,by simp [letter,r.zero]⟩
  obtain ⟨a,ha⟩ := r.sq i
  exact ⟨a,by simp [letter,ha,show (1:F)+1 = 0 from by decide +kernel]⟩

theorem collect (v u : Vec d) (l : List (Fin d)) :
    ∃ a, r.word v l * r.word u l = r.w a * r.word (v+u) l := by
  induction l with
  | nil => exact ⟨0,by simp [word,r.zero]⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := r.slide v l i (u i)
    obtain ⟨c,hc⟩ := r.double i (v i) (u i)
    refine ⟨b+(c+a),?_⟩
    rw [word,word,word,mul_assoc,← mul_assoc (r.word v l),hb,← mul_assoc (r.letter _ _),
      ← mul_assoc,r.letter_comm]
    simp only [mul_assoc,ha,r.add,Pi.add_apply]
    rw [← mul_assoc (r.letter i (v i)),hc,mul_assoc,← mul_assoc (r.letter i (v i + u i)),r.letter_comm]
    simp only [mul_assoc]

theorem proj_word (v : Vec d) (l : List (Fin d)) :
    (π (r.word v l)).2 = (l.map (fun i => v i • unit i)).sum := by
  induction l with
  | nil => rw [word,map_one]; rfl
  | cons i l ih =>
    rw [word,map_mul,List.map_cons,List.sum_cons,← ih]
    change (π (r.letter i (v i))).2 + _ = _
    rcases scalar_cases (v i) with h|h
    · rw [h,letter,if_pos rfl,map_one,zero_smul]; rfl
    · rw [h,letter,if_neg one_ne_zero,r.downX,one_smul]; rfl

theorem section_exists :
    ∃ f : Twist s →* G, (∀ a, π (f a) = a) ∧ ∀ w, f (firstFactor s w) = r.w w := by
  classical
  let l := (Finset.univ : Finset (Fin d)).toList
  have he (v : Vec d) : (π (r.word v l)).2 = v := by
    rw [r.proj_word]; unfold l; rw [Finset.sum_map_toList,vec_units]
  let R (y : G) := ∃ a v, y = r.w a * r.word v l
  have hm {x y} (hx : R x) (hy : R y) : R (x*y) := by
    obtain ⟨a,v,rfl⟩ := hx
    obtain ⟨b,u,rfl⟩ := hy
    obtain ⟨c,hc⟩ := r.collect v u l
    exact ⟨a+(b+c),v+u,by rw [mul_assoc,← mul_assoc (r.word v l),r.word_comm,
      mul_assoc (r.w b),hc,r.add,r.add]; simp only [mul_assoc]⟩
  have hw (a v) : π (r.w a * r.word v l) = (a + (π (r.word v l)).1,v) := by
    rw [map_mul,r.downW]
    refine Prod.ext ?_ ?_
    · change a + _ + cross s 0 _ = _
      simp [cross]
    · change 0 + (π (r.word v l)).2 = v
      rw [zero_add,he]
  have hi {x y} (hx : R x) (hy : R y) (h : π x = π y) : x = y := by
    obtain ⟨a,v,rfl⟩ := hx
    obtain ⟨b,u,rfl⟩ := hy
    rw [hw,hw] at h
    obtain ⟨h1,rfl⟩ := Prod.mk.inj h
    rw [add_right_cancel h1]
  let f (z : Twist s) := r.w (z.1 - (π (r.word z.2 l)).1) * r.word z.2 l
  have hf (z) : R (f z) := ⟨_,_,rfl⟩
  have hπ (z) : π (f z) = z := by unfold f; rw [hw,sub_add_cancel]; rfl
  have hr (a) : R (r.w a) := by
    have hh (t) : r.word 0 t = 1 := by
      induction t with
      | nil => rfl
      | cons i t ih => simp [word,letter,ih]
    exact ⟨a,0,by rw [hh,mul_one]⟩
  have h0 : R 1 := r.zero ▸ hr 0
  refine ⟨{
    toFun := f
    map_one' := hi (hf _) h0 (by rw [hπ,map_one]),
    map_mul' := fun x y => hi (hf _) (hm (hf _) (hf _)) (by rw [hπ,map_mul,hπ,hπ]) },
    hπ,fun a => hi (hf _) (hr a) ((hπ _).trans (r.downW _).symm)⟩

#print axioms section_exists

end Lifts
end Presentation
end Gruppen2048.Binary.Fourth.Layer
