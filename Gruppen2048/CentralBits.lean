module

public import Gruppen2048.CentralBound
public import Gruppen2048.Bits

/-!
# Binäre Spalten für die Zentralisatorschranke

Ist r = t ∘ s, so genügt es, die Ränge von s, r, I = s(im t + W)
und t(I) im ursprünglichen Vektorraum auszurechnen. Der Unterraum L
aus der Stabilisatorkette ist das Urbild von I ∩ ker t unter s.
Damit hat L die Dimension dim ker s + dim I − dim t(I).
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ}

private theorem restricted_rank (f : Module.End F (Vec d)) (U : Submodule F (Vec d)) :
    Module.finrank F (U.map f) + Module.finrank F ↥(U ⊓ f.ker) = Module.finrank F U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem CentralBlock.lower_finrank_comp (b : CentralBlock d) (W : Submodule F (Vec d))
    (hr : b.r = b.t.comp b.s) :
    Module.finrank F (b.lower W) = d + Module.finrank F (b.imageSpace W) -
      Module.finrank F b.s.range - Module.finrank F ((b.imageSpace W).map b.t) := by
  let J := b.imageSpace W ⊓ b.t.ker
  have he : b.lower W = J.comap b.s := by
    rw [b.lower_eq_comap, hr]
    ext x
    change (b.t (b.s x) ∈ (⊥ : Submodule F (Vec d)) ∧ b.s x ∈ b.imageSpace W) ↔
      (b.s x ∈ b.imageSpace W ∧ b.t (b.s x) = 0)
    rw [Submodule.mem_bot, and_comm]
  have hJ : J ≤ b.s.range := by
    rintro _ ⟨⟨x, _, rfl⟩, _⟩
    exact ⟨x, rfl⟩
  have hs := restricted_rank b.s (b.lower W)
  rw [he, Submodule.map_comap_eq_of_le hJ, inf_eq_right.mpr b.s.ker_le_comap] at hs
  have ht := restricted_rank b.t (b.imageSpace W)
  have hd := b.s.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  rw [he]
  unfold J at *
  omega

namespace CentralBits

def span (d : ℕ) (xs : List ℕ) : Submodule F (Vec d) :=
  Submodule.span F {v | v ∈ xs.map (unpack d)}

def Bounded (d : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x < 2 ^ d

variable {xs ys : List ℕ}

theorem rank_eq (h : Bounded d xs) :
    bitRank xs = Module.finrank F (span d xs) := bitRank_eq d xs h

theorem span_nil : span d [] = ⊥ := by simp [span]

theorem span_append (xs ys : List ℕ) :
    span d (xs ++ ys) = span d xs ⊔ span d ys := by
  unfold span
  rw [← Submodule.span_union]
  congr 1
  ext
  simp

theorem span_cons (x : ℕ) (xs : List ℕ) :
    span d (x :: xs) = span d xs ⊔ Submodule.span F {unpack d x} := by
  rw [show x :: xs = [x] ++ xs from rfl, span_append, sup_comm]
  simp [span]

theorem span_map {f : ℕ → ℕ} {a : Module.End F (Vec d)}
    (h : ∀ x, unpack d (f x) = a (unpack d x)) (xs : List ℕ) :
    span d (xs.map f) = (span d xs).map a := by
  unfold span
  rw [Submodule.map_span]
  congr 1
  ext
  simp [Function.comp_def, h]

def units (d : ℕ) : List ℕ := (List.range d).map (fun i => 2 ^ i)

theorem bound_units (d : ℕ) : Bounded d (units d) := by
  unfold Bounded units
  rw [List.forall_mem_map]
  intro i hi
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (List.mem_range.mp hi)

theorem span_units (d : ℕ) : span d (units d) = ⊤ := by
  apply top_unique
  intro x _
  rw [← vec_units x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  apply List.mem_map.mpr
  refine ⟨2 ^ i.val, List.mem_map_of_mem (List.mem_range.mpr i.isLt), ?_⟩
  funext j
  simp [unpack, unit, Nat.testBit_two_pow, Fin.ext_iff]

theorem span_range {f : ℕ → ℕ} {a : Module.End F (Vec d)}
    (h : ∀ x, unpack d (f x) = a (unpack d x)) :
    span d ((units d).map f) = a.range := by
  rw [span_map h, span_units, Submodule.map_top]

theorem Bounded.map {f : ℕ → ℕ} (h : Bounded d xs)
    (hf : ∀ x, x < 2 ^ d → f x < 2 ^ d) : Bounded d (xs.map f) :=
  List.forall_mem_map.mpr fun x hx => hf x (h x hx)

theorem Bounded.append (h : Bounded d xs) (h' : Bounded d ys) : Bounded d (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨h, h'⟩

theorem Bounded.cons {x : ℕ} (h : Bounded d xs) (hx : x < 2 ^ d) :
    Bounded d (x :: xs) := List.forall_mem_cons.mpr ⟨hx, h⟩

/-- Dieselbe Abbildung wie applyBits, mit primitiver Rekursion und Abbruch
bei einem Nullvektor für die Reduktion im Kernel. -/
noncomputable def act : List ℕ → ℕ → ℕ :=
  List.rec (fun _ => 0) (fun c _ ih x =>
    Bool.casesOn (Nat.beq x 0) (Nat.xor (Bool.casesOn (Nat.beq (Nat.land x 1) 1) 0 c)
      (ih (Nat.shiftRight x 1))) 0)

private theorem apply_zero (xs : List ℕ) : applyBits xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [applyBits, ih]

theorem act_eq (xs : List ℕ) (x : ℕ) : act xs x = applyBits xs x := by
  induction xs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hz : x = 0
    · subst x
      rw [apply_zero]
      rfl
    change Bool.casesOn (motive := fun _ => ℕ) (Nat.beq x 0)
      (Nat.xor (Bool.casesOn (Nat.beq (x &&& 1) 1) 0 c) (act cs (x >>> 1))) 0 = _
    have hb : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (fun h => hz (Nat.beq_eq.mp h))
    rw [hb, ih, applyBits, Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he] <;> rfl

@[csimp] theorem act_exec : act = applyBits := funext fun xs => funext (act_eq xs)

/-- Niedrige Koeffizienten zuerst, der führende Koeffizient 1 ist implizit. -/
def eval (cols : List ℕ) (p : List Bool) (x : ℕ) : ℕ :=
  List.rec x (fun b _ y => Nat.xor (Bool.casesOn b 0 x) (act cols y)) p

noncomputable def poly (g : BasisChange d) : List Bool → Module.End F (Vec d)
  | [] => 1
  | b :: p => (if b then 1 else 0) + (g.toLinearMap : Module.End F (Vec d)) * poly g p

variable {g : BasisChange d} {cols : List ℕ}

theorem poly_central (g : BasisChange d) (p : List Bool) : CentralEnd g (poly g p) := by
  intro a ha
  have hc : Commute (a.toLinearMap : Module.End F (Vec d)) g.toLinearMap :=
    congrArg LinearEquiv.toLinearMap ha.eq
  induction p with
  | nil => exact Commute.one_right _
  | cons b p ih =>
    rw [poly]
    refine Commute.add_right ?_ (hc.mul_right ih)
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _

theorem eval_eq (h : Encodes g cols) (p : List Bool) (x : ℕ) :
    unpack d (eval cols p x) = poly g p (unpack d x) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change unpack d (Bool.casesOn (motive := fun _ => ℕ) b 0 x ^^^ act cols (eval cols p x)) = _
    rw [unpack_xor, act_eq, h.apply, ih, poly, LinearMap.add_apply, mul_apply_eq_comp]
    cases b
    · simp
    · rfl

theorem eval_lt (h : Encodes g cols) (p : List Bool) (x : ℕ) (hx : x < 2 ^ d) :
    eval cols p x < 2 ^ d := by
  cases p with
  | nil => exact hx
  | cons b p =>
    change Bool.casesOn (motive := fun _ => ℕ) b 0 x ^^^ act cols (eval cols p x) < _
    rw [act_eq]
    exact Nat.xor_lt_two_pow (by cases b; exact Nat.two_pow_pos _; exact hx)
      (applyBits_lt h.2.1 _)

theorem iterate_eq {f : ℕ → ℕ} {a : Vec d → Vec d}
    (h : ∀ x, unpack d (f x) = a (unpack d x)) (m x : ℕ) :
    unpack d (f^[m] x) = a^[m] (unpack d x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

theorem iterate_lt {f : ℕ → ℕ} (h : ∀ x, x < 2 ^ d → f x < 2 ^ d)
    (m x : ℕ) (hx : x < 2 ^ d) : f^[m] x < 2 ^ d := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih

end CentralBits
end Gruppen2048.Binary
