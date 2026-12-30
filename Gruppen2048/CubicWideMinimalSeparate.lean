module

public import Gruppen2048.CubicWideMinimalVerified

/-! Reject an isomorphism by exhausting the possible images of a
short list of vectors. Besides the vector colours, a common invertible
linear map must carry all the quadratic values to their proposed images. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Witness

variable {d m r : ℕ} {ps : Places}

structure Describes (a : Row) (s : Family d r) : Prop where
  col : ∀ x < 2^d, shadeOf a.colors x = shade s (unpack d x)
  val : ∀ x < 2^d, valueOf a.words x < 2^r ∧ unpack r (valueOf a.words x) = quad s (unpack d x)

theorem describes (hp : GoodPlaces d m ps) (hd : d ≤ 6) {a : Row}
    (h : checkRow d m r (tables d ps) a = true) :
    ∃ s : Family d r, middleSpace s = rowSpan hp a ∧ Describes a s := by
  simp only [checkRow,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  obtain ⟨s,hs⟩ := rows_exists hp (rs := a.rs) (e := r) ⟨h1,h2,h3⟩
  refine ⟨s,rows_middle hp hs,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← h4]
    exact code_shade hp hs hd hx
  · have he : valueOf a.words x = evalWord d ps a.rs x := by
      rw [← sameList_eq h5,valueOf,pack_map]
      rfl
    rw [he]
    exact ⟨(pack_bound _ _).trans_eq (by rw [h1]),evalWord_eq hp hs hx⟩

def consistent (a b : Row) (deep : Bool) (S : List (ℕ × ℕ)) : Bool :=
  S.all (fun p => Nat.beq (shadeOf a.colors p.1) (shadeOf b.colors p.2)) &&
    (!deep || addAll [(0,0)] (S.map fun p => (valueOf a.words p.1,valueOf b.words p.2)))

def possible (d : ℕ) (a b : Row) (deep : Bool) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | v::vs, S => (List.range (2^d)).any fun w =>
      consistent a b deep (extend S v w) && possible d a b deep vs (extend S v w)

variable {a b : Row} {s t : Family d r} {P : First d}
    (ha : Describes a s) (hb : Describes b t)
    (he : movedSpace P (middleSpace s) = middleSpace t)

include ha hb he in
theorem consistent_true (deep : Bool) {S : List (ℕ × ℕ)} (hs : Maps P S) :
    consistent a b deep S = true := by
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  rw [consistent,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun p hp => ?_
    obtain ⟨h1,h2,h3⟩ := hs p hp
    rw [Nat.beq_eq,ha.col _ h1,hb.col _ h2,← h3,shade_move hq]
  · refine Or.inr (addAll_true Q ?_ ?_)
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩
    · intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      obtain ⟨h1,h2,h3⟩ := hs p hp
      obtain ⟨hl,hm⟩ := ha.val _ h1
      obtain ⟨hr,hn⟩ := hb.val _ h2
      exact ⟨hl,hr,by rw [hm,hn,hq,h3]⟩

include ha hb he in
theorem possible_true (deep : Bool) (vs : List ℕ) (hv : ∀ v ∈ vs, v < 2^d)
    {S : List (ℕ × ℕ)} (hs : Maps P S) : possible d a b deep vs S = true := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨w,hw,hh⟩ := image_number P v
    have hu := extend_maps hs (hv v List.mem_cons_self) hw hh
    rw [possible,List.any_eq_true]
    exact ⟨w,List.mem_range.mpr hw,Bool.and_eq_true_iff.mpr ⟨consistent_true ha hb he deep hu,
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hu⟩⟩

def rejects (d : ℕ) (a b : Row) (u : Bool × List ℕ) :=
  u.2.all (fun x => Nat.blt x (2^d)) && !possible d a b u.1 u.2 [(0,0)]

theorem rejects_sound (hp : GoodPlaces d m ps) (hd : d ≤ 6)
    (h1 : checkRow d m r (tables d ps) a = true) (h2 : checkRow d m r (tables d ps) b = true)
    {u : Bool × List ℕ} (hu : rejects d a b u = true) (P : First d) :
    movedSpace P (rowSpan hp a) ≠ rowSpan hp b := by
  obtain ⟨s,hs,hc⟩ := describes hp hd h1
  obtain ⟨t,ht,hf⟩ := describes hp hd h2
  rw [← hs,← ht]
  intro he
  simp only [rejects,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hu
  have hh := possible_true hc hf he u.1 u.2 hu.1 (S := [(0,0)]) (by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩)
  simp [hh] at hu

#print axioms rejects_sound

end Gruppen2048.Binary.Third.Wide.Minimal
