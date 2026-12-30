module

public import Gruppen2048.CubicWitnessMain

/-! Reject two parent spaces by extending a partial correspondence
between their vector colors and quadratic values. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Cross

open Pairing Wide Witness

variable {d n e : ℕ} {ps : Places} {s t : Family d e}

structure Paint where
  colors : ℕ
  words : List ℕ

def paint (d : ℕ) (ps : Places) (rs : List ℕ) : Paint :=
  ⟨code d (tableA d ps) (tableB d ps) (tableC d ps) rs,
    rs.map fun x => applyBits (evalTable d ps) x⟩

def Paint.Matches (a : Paint) (s : Family d e) : Prop :=
  ∀ x < 2^d, shadeOf a.colors x = shade s (unpack d x) ∧ valueOf a.words x < 2^e ∧
    unpack e (valueOf a.words x) = quad s (unpack d x)

theorem paint_matches (hp : GoodPlaces d n ps) (hd : d ≤ 6) {rs : List ℕ}
    (hr : SolveRows hp s rs) : (paint d ps rs).Matches s := by
  intro x hx
  refine ⟨code_shade hp hr hd hx,?_⟩
  have he : valueOf (paint d ps rs).words x = evalWord d ps rs x := by
    rw [paint,valueOf,pack_map]
    rfl
  rw [he]
  exact ⟨(pack_bound _ _).trans_eq (by rw [hr.1]),evalWord_eq hp hr hx⟩

def agrees (a b : Paint) (S : List (ℕ × ℕ)) (v w : ℕ) :=
  S.all (fun p => Nat.beq (shadeOf a.colors (v ^^^ p.1)) (shadeOf b.colors (w ^^^ p.2))) &&
    addAll [(0,0)] ((extend S v w).map fun p => (valueOf a.words p.1,valueOf b.words p.2))

def possible (d : ℕ) (a b : Paint) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | v::vs, S => (List.range (2^d)).any fun w =>
      agrees a b S v w && possible d a b vs (extend S v w)

theorem possible_true {a b : Paint} (ha : a.Matches s) (hb : b.Matches t)
    {P : First d} {Q : First e} (h : ∀ x, Q (quad s x) = quad t (P x))
    (vs : List ℕ) (hv : ∀ v ∈ vs, v < 2^d) {S : List (ℕ × ℕ)} (hs : Maps P S) :
    possible d a b vs S = true := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨w,hw,he⟩ := image_number P v
    have ht := extend_maps hs (hv v List.mem_cons_self) hw he
    rw [possible,List.any_eq_true]
    refine ⟨w,List.mem_range.mpr hw,Bool.and_eq_true_iff.mpr ⟨?_,
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ht⟩⟩
    rw [agrees,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := ht (v ^^^ p.1,w ^^^ p.2)
        (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      change P (unpack d (v ^^^ p.1)) = unpack d (w ^^^ p.2) at h3
      rw [Nat.beq_eq,(ha _ h1).1,(hb _ h2).1,← h3,shade_move h]
    · refine addAll_true Q ?_ ?_
      · intro p hp
        rw [List.mem_singleton.mp hp]
        exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩
      · intro p hp
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1,h2,h3⟩ := ht _ hr
        refine ⟨(ha _ h1).2.1,(hb _ h2).2.1,?_⟩
        change Q (unpack e (valueOf a.words r.1)) = unpack e (valueOf b.words r.2)
        rw [(ha _ h1).2.2,(hb _ h2).2.2,h,h3]

def different (d : ℕ) (a b : Paint) (vs : List ℕ) : Bool :=
  vs.all (fun v => Nat.blt v (2^d)) && !possible d a b vs [(0,0)]

theorem different_sound {a b : Paint} (ha : a.Matches s) (hb : b.Matches t)
    {vs : List ℕ} (h : different d a b vs = true) (P : First d) :
    movedSpace P (middleSpace s) ≠ middleSpace t := by
  intro he
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  obtain ⟨hl,hn⟩ := Bool.and_eq_true_iff.mp h
  have ht := possible_true ha hb hq vs
    (fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp hl x hx)) (S := [(0,0)]) (by
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩)
  simp [ht] at hn

#print axioms different_sound

end Gruppen2048.Binary.Third.Small.Cross
