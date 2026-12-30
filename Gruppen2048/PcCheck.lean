module

public import Gruppen2048.PcHom

/-!
Eine Prüfung der Relationen allein durch Multiplizieren von Bitwörtern.
Die Ungleichungen zu den Wortlängen werden nur für die Rückrichtung benötigt.
-/

@[expose] public section

namespace Gruppen2048.PC

def checks (f : ℕ → ℕ → ℕ) : Code → List ℕ → Bool
  | [], [] => true
  | r :: rs, x :: xs =>
    checks f rs xs && (f x x == eval f xs r.sq) &&
      (xs.map (f x) == r.images.map (fun v => f (eval f xs v) x))
  | _, _ => false

def okStep (r : Row) (rs : Code) : Bool :=
  let f := mul rs
  checks f rs r.images && (eval f r.images r.sq == r.sq) &&
    (r.images.map (fun v => f (eval f r.images v) r.sq) ==
      (List.range rs.length).map (fun i => f r.sq (2^i)))

def ok : Code → Bool
  | [] => true
  | r :: rs => ok rs && okStep r rs

def Realizes (rs : Code) : Prop :=
  ∃ (H : Type) (_ : Group H) (xs : List H), Presents rs xs

variable {H : Type} [Group H] {rs ss : Code} {xs : List H}

/-- Eindeutigkeit innerhalb des Wertebereichs. Sie gilt auch nach Weglassen
der vordersten Erzeuger, dann noch im ursprünglichen Umgebungsraum. -/
def UniqueWords (rs : Code) (xs : List H) : Prop :=
  ∀ ⦃a b : ℕ⦄, a < 2 ^ rs.length → b < 2 ^ rs.length → word xs a = word xs b → a = b

theorem Presents.unique (h : Presents rs xs) : UniqueWords rs xs := by
  intro a b ha hb he
  exact congrArg Fin.val (h.bij.1 (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) he)

theorem UniqueWords.tail {x : H} {r : Row} (h : UniqueWords (r :: rs) (x :: xs)) :
    UniqueWords rs xs := by
  intro a b ha hb he
  have hh : Nat.bit false a = Nat.bit false b := h (bit_lt_pow_succ ha) (bit_lt_pow_succ hb)
    (by simp only [word, testBit_zero_of_bit, Bool.false_eq_true, ↓reduceIte, shr_one_bit, he])
  simpa only [shr_one_bit] using congrArg (· >>> 1) hh

theorem UniqueWords.lists (h : UniqueWords rs xs) {as bs : List ℕ}
    (ha : ∀ a ∈ as, a < 2 ^ rs.length) (hb : ∀ b ∈ bs, b < 2 ^ rs.length)
    (he : as.map (word xs) = bs.map (word xs)) : as = bs := by
  induction as generalizing bs with
  | nil => simpa using he.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at he
    | cons b bs =>
      rw [List.forall_mem_cons] at ha hb
      rw [List.map_cons, List.map_cons, List.cons.injEq] at he
      rw [h ha.1 hb.1 he.1, ih ha.2 hb.2 he.2]

private theorem conjugate_iff (x : H) (ys zs : List H) :
    ys.map (fun y => x * y * x⁻¹) = zs ↔ ys.map (x * ·) = zs.map (· * x) := by
  induction ys generalizing zs with
  | nil => simp
  | cons y ys ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq, ih, mul_inv_eq_iff_eq_mul]

theorem Relations.of_checks (h : Relations rs xs) {ys : List ℕ}
    (hc : checks (mul rs) ss ys = true) : Relations ss (ys.map (word xs)) := by
  induction ss generalizing ys with
  | nil => cases ys <;> trivial
  | cons r ss ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [checks, Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨ih hc.1.1, ?_, ?_⟩
      · rw [pow_two, ← h.word_mul, hc.1.2, h.word_eval]
      · apply (conjugate_iff _ _ _).mpr
        have he := congrArg (List.map (word xs)) hc.2
        simpa only [List.map_map, Function.comp_def, h.word_mul, h.word_eval] using he

theorem Relations.to_checks (h : Relations rs xs) (hu : UniqueWords rs xs)
    (hb : Bounded rs) {ys : List ℕ} (hy : ∀ y ∈ ys, y < 2 ^ rs.length)
    (hr : Relations ss (ys.map (word xs))) : checks (mul rs) ss ys = true := by
  induction ss generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons r ss ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.forall_mem_cons] at hy
      rw [List.map_cons, Relations] at hr
      simp only [checks, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨ih hy.2 hr.1, hu (hb.mul_lt hy.1 hy.1) (hb.eval_lt hy.2 _) ?_⟩,
        hu.lists ?_ ?_ ?_⟩
      · rw [h.word_mul, h.word_eval, ← pow_two, hr.2.1]
      · rw [List.forall_mem_map]
        exact fun a ha => hb.mul_lt hy.1 (hy.2 a ha)
      · rw [List.forall_mem_map]
        exact fun _ _ => hb.mul_lt (hb.eval_lt hy.2 _) hy.1
      · have he := (conjugate_iff _ _ _).mp hr.2.2
        simpa only [List.map_map, Function.comp_def, h.word_mul, h.word_eval] using he

end Gruppen2048.PC
