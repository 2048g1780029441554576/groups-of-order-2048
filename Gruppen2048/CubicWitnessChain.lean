module

public import Gruppen2048.CubicMomentMain

/-! Lagrange-Kette: eine Untergruppe von GL(d) hat höchstens so viele
Elemente wie das Produkt der Kandidatenzahlen entlang einer Basis. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Witness

open Pairing

variable {d e : ℕ}

/-- Verträglichkeit einer Basisabbildung mit einer Färbung und einer quadratischen Abbildung. -/
def Keeps (c : Vec d → ℕ) (q : Vec d → Vec e) (P : First d) : Prop :=
  (∀ x, c (P x) = c x) ∧ ∃ Q : Vec e ≃ₗ[F] Vec e, ∀ x, Q (q x) = q (P x)

/-- Elemente, die alle Vektoren der Liste festhalten. -/
def Fixer (H : Subgroup (First d)) (us : List (Vec d)) : Type :=
  {P : First d // P ∈ H ∧ ∀ u ∈ us, P u = u}

instance (H : Subgroup (First d)) (us : List (Vec d)) : Finite (Fixer H us) :=
  Finite.of_injective (fun P : Fixer H us => P.val) Subtype.val_injective

theorem fixer_step (H : Subgroup (First d)) (us : List (Vec d)) (v : Vec d) (L : List ℕ)
    (hL : ∀ P ∈ H, (∀ u ∈ us, P u = u) → ∃ w ∈ L, unpack d w = P v) :
    Nat.card (Fixer H us) ≤ L.length * Nat.card (Fixer H (v::us)) := by
  classical
  let I := {w : Vec d // ∃ P ∈ H, (∀ u ∈ us, P u = u) ∧ P v = w}
  let σ : I → First d := fun w => w.property.choose
  have hσ (w : I) : σ w ∈ H ∧ (∀ u ∈ us, σ w u = u) ∧ σ w v = w.val := w.property.choose_spec
  let f : Fixer H us → I × Fixer H (v::us) := fun P =>
    let w : I := ⟨P.val v,P.val,P.property.1,P.property.2,rfl⟩
    (w,⟨(σ w)⁻¹ * P.val,H.mul_mem (H.inv_mem (hσ w).1) P.property.1,by
      intro u hu
      change (σ w).symm (P.val u) = u
      rw [LinearEquiv.symm_apply_eq]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hσ w).2.2.symm
      · rw [P.property.2 u hu,(hσ w).2.1 u hu]⟩)
  have hf : Function.Injective f := by
    intro P P' h
    have h1 : (f P).1 = (f P').1 := congrArg Prod.fst h
    have h2 : (σ (f P).1)⁻¹ * P.val = (σ (f P').1)⁻¹ * P'.val :=
      congrArg (fun z => z.2.val) h
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  have hI : Nat.card I ≤ L.length := by
    have hs : ∀ w : I, ∃ i : Fin L.length, unpack d L[i] = w.val := by
      rintro ⟨w,P,hP,hu,rfl⟩
      obtain ⟨x,hx,he⟩ := hL P hP hu
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i,hi⟩,he⟩
    choose g hg using hs
    have hi : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a,← hg b,h])
    exact (Nat.card_le_card_of_injective g hi).trans_eq (Nat.card_fin _)
  calc
    _ ≤ Nat.card (I × Fixer H (v::us)) := Nat.card_le_card_of_injective f hf
    _ = Nat.card I * Nat.card (Fixer H (v::us)) := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hI

theorem fixer_done (H : Subgroup (First d)) (us : List (Vec d))
    (hu : ∀ P : First d, (∀ u ∈ us, P u = u) → P = 1) : Nat.card (Fixer H us) ≤ 1 := by
  have : Subsingleton (Fixer H us) := ⟨fun P Q => Subtype.ext
    ((hu P.val P.property.2).trans (hu Q.val Q.property.2).symm)⟩
  exact Finite.card_le_one_iff_subsingleton.mpr this

/-- Teilabbildung auf dem Koordinatenraum der zweiten Schicht. -/
def addAll : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, [] => true
  | M, (a,b)::l => M.all (fun p => Nat.beq p.1 a == Nat.beq p.2 b) &&
      addAll (if M.any (fun p => Nat.beq p.1 a) then M
        else M ++ M.map fun p => (p.1 ^^^ a,p.2 ^^^ b)) l

/-- Ein Paar passender Werte. -/
def Pairs (Q : Vec e ≃ₗ[F] Vec e) (M : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ M, p.1 < 2^e ∧ p.2 < 2^e ∧ Q (unpack e p.1) = unpack e p.2

theorem addAll_true (Q : Vec e ≃ₗ[F] Vec e) {M l : List (ℕ × ℕ)} (hM : Pairs Q M)
    (hl : Pairs Q l) : addAll M l = true := by
  induction l generalizing M with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,hab⟩ := hl (a,b) List.mem_cons_self
    rw [addAll,Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro p hp
      obtain ⟨h1,h2,h3⟩ := hM p hp
      rw [beq_iff_eq,Bool.eq_iff_iff,Nat.beq_eq,Nat.beq_eq]
      constructor
      · intro h
        exact unpack_inj h2 hb (by rw [← h3,h,hab])
      · intro h
        exact unpack_inj h1 ha (Q.injective (by rw [h3,h,hab]))
    · refine ih ?_ fun p hp => hl p (List.mem_cons_of_mem _ hp)
      split
      · exact hM
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hM p hp
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
          obtain ⟨h1,h2,h3⟩ := hM r hr
          exact ⟨Nat.xor_lt_two_pow h1 ha,Nat.xor_lt_two_pow h2 hb,by
            rw [unpack_xor,unpack_xor,map_add,h3,hab]⟩

/-- Fortsetzung der Teilabbildung `S` um v ↦ w; `none` bei Widerspruch. -/
def fits (c q : ℕ → ℕ) (deep : Bool) (S : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  S.all (fun p => Nat.beq (c (v ^^^ p.1)) (c (w ^^^ p.2))) &&
    (!deep || addAll [(0,0)] ((S.map fun p => (q p.1,q p.2)) ++
      S.map fun p => (q (v ^^^ p.1),q (w ^^^ p.2))))

def extend (S : List (ℕ × ℕ)) (v w : ℕ) : List (ℕ × ℕ) :=
  S ++ S.map fun p => (v ^^^ p.1,w ^^^ p.2)

/-- Vorausschau: es gibt passende Bilder für alle weiteren Vektoren. -/
def ahead (d : ℕ) (c q : ℕ → ℕ) (deep : Bool) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | v::vs, S => (List.range (2^d)).any fun w => fits c q deep S v w && ahead d c q deep vs (extend S v w)

/-- Kandidaten für das Bild von v, wenn `S` festgehalten wird. -/
def choices (d : ℕ) (c q : ℕ → ℕ) (deep : Bool) (S : List ℕ) (v : ℕ) (look : List ℕ) : List ℕ :=
  (List.range (2^d)).filter fun w => fits c q deep (S.map fun s => (s,s)) v w &&
    ahead d c q deep look (extend (S.map fun s => (s,s)) v w)

/-- Produkt der Kandidatenzahlen; 0 steht für eine ungültige Kette. -/
def chain (d : ℕ) (c q : ℕ → ℕ) (deep : Bool) : List ℕ → List (ℕ × List ℕ) → ℕ
  | S, [] => if (List.range d).all (fun i => S.any fun s => Nat.beq s (2^i)) then 1 else 0
  | S, (v,look)::l => (choices d c q deep S v look).length *
      chain d c q deep (S ++ S.map fun s => v ^^^ s) l

def goodChain (d : ℕ) (l : List (ℕ × List ℕ)) : Bool :=
  l.all fun p => Nat.blt p.1 (2^d) && p.2.all fun v => Nat.blt v (2^d)

section
variable {c q : ℕ → ℕ} {cv : Vec d → ℕ} {qv : Vec d → Vec e}
  (hc : ∀ x < 2^d, c x = cv (unpack d x)) (hq : ∀ x < 2^d, q x < 2^e ∧ unpack e (q x) = qv (unpack d x))

def Maps (P : First d) (S : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.1 < 2^d ∧ p.2 < 2^d ∧ P (unpack d p.1) = unpack d p.2

include hc hq in
theorem fits_true {P : First d} (hP : Keeps cv qv P) (deep : Bool) {S : List (ℕ × ℕ)}
    (hS : Maps P S) {v w : ℕ} (hv : v < 2^d) (hw : w < 2^d)
    (hvw : P (unpack d v) = unpack d w) : fits c q deep S v w = true := by
  obtain ⟨hcol,Q,hQ⟩ := hP
  have hx {p : ℕ × ℕ} (hp : p ∈ S) :
      v ^^^ p.1 < 2^d ∧ w ^^^ p.2 < 2^d ∧ P (unpack d (v ^^^ p.1)) = unpack d (w ^^^ p.2) := by
    obtain ⟨h1,h2,h3⟩ := hS p hp
    exact ⟨Nat.xor_lt_two_pow hv h1,Nat.xor_lt_two_pow hw h2,by
      rw [unpack_xor,unpack_xor,map_add,hvw,h3]⟩
  have hqq {a b : ℕ} (ha : a < 2^d) (hb : b < 2^d) (hab : P (unpack d a) = unpack d b) :
      q a < 2^e ∧ q b < 2^e ∧ Q (unpack e (q a)) = unpack e (q b) :=
    ⟨(hq a ha).1,(hq b hb).1,by rw [(hq a ha).2,(hq b hb).2,hQ,hab]⟩
  rw [fits,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨h1,h2,h3⟩ := hx hp
    rw [Nat.beq_eq,hc _ h1,hc _ h2,← h3,hcol]
  · refine Or.inr (addAll_true Q ?_ ?_)
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,by simp⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1,h2,h3⟩ := hS r hr
        exact hqq h1 h2 h3
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
        obtain ⟨h1,h2,h3⟩ := hx hr
        exact hqq h1 h2 h3

theorem extend_maps {P : First d} {S : List (ℕ × ℕ)} (hS : Maps P S) {v w : ℕ}
    (hv : v < 2^d) (hw : w < 2^d) (hvw : P (unpack d v) = unpack d w) :
    Maps P (extend S v w) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hS p hp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1,h2,h3⟩ := hS r hr
    exact ⟨Nat.xor_lt_two_pow hv h1,Nat.xor_lt_two_pow hw h2,by
      rw [unpack_xor,unpack_xor,map_add,hvw,h3]⟩

theorem image_number (P : First d) (v : ℕ) : ∃ w < 2^d, P (unpack d v) = unpack d w := by
  obtain ⟨w,hw⟩ := (unpack_bijective d).2 (P (unpack d v))
  exact ⟨w.val,w.isLt,hw.symm⟩

include hc hq in
theorem ahead_true {P : First d} (hP : Keeps cv qv P) (deep : Bool) (vs : List ℕ)
    (hvs : ∀ v ∈ vs, v < 2^d) {S : List (ℕ × ℕ)} (hS : Maps P S) :
    ahead d c q deep vs S = true := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    have hv := hvs v List.mem_cons_self
    obtain ⟨w,hw,he⟩ := image_number P v
    rw [ahead,List.any_eq_true]
    refine ⟨w,List.mem_range.mpr hw,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨fits_true hc hq hP deep hS hv hw he,
      ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) (extend_maps hS hv hw he)⟩

include hc hq in
theorem chain_bound (H : Subgroup (First d)) (hH : ∀ P ∈ H, Keeps cv qv P) (deep : Bool)
    (l : List (ℕ × List ℕ)) (hl : goodChain d l = true)
    (S : List ℕ) (hS : ∀ s ∈ S, s < 2^d) (hs : 0 ∈ S) (hne : chain d c q deep S l ≠ 0)
    (us : List (Vec d)) (hus : ∀ P : First d, (∀ u ∈ us, P u = u) → ∀ s ∈ S, P (unpack d s) = unpack d s) :
    Nat.card (Fixer H us) ≤ chain d c q deep S l := by
  induction l generalizing S us with
  | nil =>
    rw [chain] at hne ⊢
    split at hne
    · next h =>
      rw [ite_eq_left h]
      refine fixer_done H us fun P hP => ?_
      apply LinearEquiv.ext
      intro x
      change P x = x
      rw [← vec_units x,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      obtain ⟨s,hs,he⟩ := List.any_eq_true.mp
        (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
      have hh := hus P hP s hs
      rw [Nat.beq_eq.mp he,deltaWords_unpack_pow] at hh
      rw [hh]
    · exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨v,look⟩ := a
    rw [goodChain,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true] at hl
    obtain ⟨⟨hv,hlook⟩,hl⟩ := hl
    rw [chain] at hne ⊢
    refine (fixer_step H us (unpack d v) (choices d c q deep S v look) ?_).trans
      (Nat.mul_le_mul_left _ (ih hl _ ?_ (List.mem_append_left _ hs) (Nat.ne_zero_of_mul_ne_zero_right hne) _ ?_))
    · intro P hP hu
      obtain ⟨w,hw,he⟩ := image_number P v
      refine ⟨w,?_,he.symm⟩
      have hm : Maps P (S.map fun s => (s,s)) := by
        intro p hp
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
        exact ⟨hS s hs,hS s hs,hus P hu s hs⟩
      rw [choices,List.mem_filter,List.mem_range,Bool.and_eq_true]
      exact ⟨hw,fits_true hc hq (hH P hP) deep hm hv hw he,
        ahead_true hc hq (hH P hP) deep look (fun u hu => Nat.blt_eq.mp (hlook u hu))
          (extend_maps hm hv hw he)⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hS s hs
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
        exact Nat.xor_lt_two_pow hv (hS r hr)
    · intro P hP s hs
      have h1 := hus P fun u hu => hP u (List.mem_cons_of_mem _ hu)
      rcases List.mem_append.mp hs with hs | hs
      · exact h1 s hs
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
        rw [unpack_xor,map_add,h1 r hr,hP _ List.mem_cons_self]

end

end Gruppen2048.Binary.Third.Witness
