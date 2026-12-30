module

public import Gruppen2048.CubicSmallInk

/-! Apply the cross comparison to the refined paint. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Tint

open Pairing Wide Witness Cross

variable {d n e : ℕ} {ps : Places} {s t : Family d e}

def colored (d e : ℕ) (ps : Places) (r : Row) : Paint :=
  ⟨ink d e r,(paint d ps r.rs).words⟩

def Matches (a : Paint) (s : Family d e) : Prop :=
  ∀ x < 2^d, shadeOf a.colors x = localMass s (unpack d x) ∧ valueOf a.words x < 2^e ∧
    unpack e (valueOf a.words x) = quad s (unpack d x)

theorem colored_ok (hp : GoodPlaces d n ps) (hd : d ≤ 6) {r : Row}
    (hr : SolveRows hp s r.rs) (hc : basic d n e (tables d ps) r = true) :
    Matches (colored d e ps r) s :=
  fun x hx => ⟨ink_eq hp hd hr hc hx,(paint_matches hp hd hr x hx).2⟩

theorem ink_possible {a b : Paint} (ha : Matches a s) (hb : Matches b t)
    {P : First d} {Q : First e} (h : ∀ x, Q (quad s x) = quad t (P x))
    (vs : List ℕ) (hv : ∀ v ∈ vs, v < 2^d) {S : List (ℕ × ℕ)} (hs : Maps P S) :
    Cross.possible d a b vs S = true := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨w,hw,he⟩ := image_number P v
    have ht := extend_maps hs (hv v List.mem_cons_self) hw he
    rw [Cross.possible,List.any_eq_true]
    refine ⟨w,List.mem_range.mpr hw,Bool.and_eq_true_iff.mpr ⟨?_,
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ht⟩⟩
    rw [agrees,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := ht (v ^^^ p.1,w ^^^ p.2)
        (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      change P (unpack d (v ^^^ p.1)) = unpack d (w ^^^ p.2) at h3
      rw [Nat.beq_eq,(ha _ h1).1,(hb _ h2).1,← h3,local_move h]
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

theorem ink_different {a b : Paint} (ha : Matches a s) (hb : Matches b t)
    {vs : List ℕ} (h : different d a b vs = true) (P : First d) :
    movedSpace P (middleSpace s) ≠ middleSpace t := by
  intro he
  obtain ⟨Q,hq⟩ := (middle_match_iff _ _ _).mp he
  obtain ⟨hl,hn⟩ := Bool.and_eq_true_iff.mp h
  have ht := ink_possible ha hb hq vs
    (fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp hl x hx)) (S := [(0,0)]) (by
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩)
  simp [ht] at hn

#print axioms ink_different

end Gruppen2048.Binary.Third.Small.Tint
