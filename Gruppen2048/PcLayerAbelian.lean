module

public import Gruppen2048.PcLayerEighth
public import Mathlib.Data.ZMod.Basic

/-!
# Ein zyklischer Quotient zur Trennung von sechs Paaren in [2,2,2,2,3]

Im positiven Fall liefern elf Restklassen Bilder für die Erzeuger.
Im negativen Fall sind alle sechzehnten Potenzen der Erzeuger entweder
trivial oder ein und derselbe Kommutator. In jedem abelschen Bild hat
dann jedes Element eine triviale sechzehnte Potenz.
-/

@[expose] public section

namespace Gruppen2048.PC

abbrev Cyclic32 := Multiplicative (ZMod 32)

/-- Ein Element hat unter einem Homomorphismus in die zyklische Gruppe
der Ordnung 32 ein Bild mit nichttrivialer sechzehnter Potenz. -/
def abelianFlag (G : Type) [Group G] : Prop :=
  ∃ (f : G →* Cyclic32) (x : G), f x ^ 16 ≠ 1

theorem abelianFlag_iff {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    abelianFlag G ↔ abelianFlag H := by
  constructor
  · rintro ⟨f,x,h⟩
    exact ⟨f.comp e.symm.toMonoidHom, e x, by simpa using h⟩
  · rintro ⟨f,x,h⟩
    exact ⟨f.comp e.toMonoidHom, e.symm x, by simpa using h⟩

namespace AbelianTest

/-- In einer abelschen Gruppe wirken alle Konjugationen trivial. -/
def fits : Code → List Cyclic32 → Bool
  | [], [] => true
  | r :: rs, x :: xs =>
    fits rs xs && decide (x ^ 2 = word xs r.sq) && decide (xs = r.images.map (word xs))
  | _, _ => false

theorem fits_sound {rs : Code} {xs : List Cyclic32} (h : fits rs xs = true) :
    Relations rs xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> trivial
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨ih h.1.1,h.1.2,?_⟩
      rw [← h.2]
      have he : (fun y : Cyclic32 => x * y * x⁻¹) = id := by
        funext y
        rw [mul_comm x, mul_inv_cancel_right]
        rfl
      rw [he, List.map_id]

def values : List Cyclic32 :=
  ([1,31,2,30,28,0,0,24,0,0,16] : List ℕ).map fun i => Multiplicative.ofAdd (i : ZMod 32)

/-- Die Gleichung xy = z(yx) bezeugt z als Kommutator. -/
def witness (rs : Code) (p : ℕ × ℕ) : Bool :=
  mul rs p.1 p.2 == mul rs 1024 (mul rs p.2 p.1)

def power (rs : Code) (i : ℕ) : ℕ :=
  Quick.eighth rs (Quick.fast rs i i)

def obstruction (rs : Code) : Bool :=
  [(19,35),(3,12),(3,76),(3,92)].any (witness rs) &&
    (List.range rs.length).all fun j =>
      let z := power rs (2 ^ j)
      z == 0 || z == 1024

variable {G : Type} [Group G] {rs : Code} {xs : List G}

theorem witness_sound (hp : Presents rs xs) (f : G →* Cyclic32) {p : ℕ × ℕ}
    (h : witness rs p = true) : f (word xs 1024) = 1 := by
  have he := congrArg (word xs) (beq_iff_eq.mp h)
  simp only [hp.rels.word_mul] at he
  have hf := congrArg f he
  simp only [map_mul] at hf
  apply mul_right_cancel (b := f (word xs p.2) * f (word xs p.1))
  rw [← hf, one_mul, mul_comm]

theorem power_spec (hp : Presents rs xs) (hb : Bounded rs)
    (i : ℕ) (hi : i < 2 ^ rs.length) : word xs (power rs i) = word xs i ^ 16 := by
  rw [power, Quick.fast_eq hp.rels hp.unique hb _ _ hi hi,
    Quick.eighth_spec hp hb _ (hb.mul_lt hi hi), hp.rels.word_mul,
    ← pow_two, ← pow_mul]

theorem obstruction_sound (hp : Presents rs xs) (hb : Bounded rs)
    (h : obstruction rs = true) : ¬ abelianFlag G := by
  rintro ⟨f, x, hx⟩
  simp only [obstruction, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨y,_,hy⟩,hpows⟩ := h
  have hcomm := witness_sound hp f hy
  have he : (powMonoidHom 16).comp f = 1 := by
    apply hp.hom_ext_getElem
    intro j hj
    change f xs[j] ^ 16 = 1
    have hj' : j < rs.length := by rwa [← hp.rels.length]
    have hlt : 2 ^ j < (2 : ℕ) ^ rs.length := Nat.pow_lt_pow_right (by decide) hj'
    rw [← map_pow, ← word_single xs j hj, ← power_spec hp hb _ hlt]
    rcases hpows j hj' with eq | eq
    · rw [eq, word_zero, map_one]
    · rw [eq, hcomm]
  exact hx (DFunLike.congr_fun he x)

end AbelianTest

open AbelianTest in
def abelianCheck (rs : Code) (flag : Bool) : Bool :=
  if flag then fits rs values else obstruction rs

open AbelianTest in
theorem abelianCheck_sound {G : Type} [Group G] {rs : Code} {xs : List G} {flag : Bool}
    (hp : Presents rs xs) (hb : Bounded rs) (h : abelianCheck rs flag = true) :
    abelianFlag G ↔ flag = true := by
  cases flag with
  | false => exact iff_of_false (obstruction_sound hp hb h) (by decide)
  | true =>
    have hv : Relations rs values := fits_sound h
    refine iff_of_true ⟨hp.lift hv, word xs 1, ?_⟩ rfl
    rw [hp.lift_word hv]
    decide +kernel

end Gruppen2048.PC
