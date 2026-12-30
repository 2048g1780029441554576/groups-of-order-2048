module

public import Gruppen2048.CubicSupportPack
public import Gruppen2048.CubicUnpack
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.FieldTheory.Finiteness

/-! Jede Ebene besitzt genau ein geordnetes Paar `a < b < a ⊕ b` von
Codes ihrer drei von null verschiedenen Vektoren. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Support

open Pairing

theorem xor_zero_eq {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  have hh := congrArg (· ^^^ b) h
  simpa [Nat.xor_assoc] using hh

def planeList (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2^k)).flatMap fun a =>
    ((List.range (2^k)).filter fun b =>
      decide (0 < a) && (decide (a < b) && decide (b < a ^^^ b))).map fun b => (a,b)

theorem mem_planeList {k a b : ℕ} : (a,b) ∈ planeList k ↔
    a < 2^k ∧ b < 2^k ∧ 0 < a ∧ a < b ∧ b < a ^^^ b := by
  simp only [planeList,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha,b',⟨hb,h0,h1,h2⟩,rfl,rfl⟩
    exact ⟨ha,hb,h0,h1,h2⟩
  · rintro ⟨ha,hb,h0,h1,h2⟩
    exact ⟨a,ha,b,⟨hb,h0,h1,h2⟩,rfl,rfl⟩

theorem planeList_nodup (k : ℕ) : (planeList k).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_,?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp fun {a c} hn => ?_
    intro p hp hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,hh⟩ := List.mem_map.mp hq
    exact hn (Prod.mk.inj hh).1.symm

variable {V : Type} [AddCommGroup V] [Module F V] {k : ℕ} (E : Vec k ≃ₗ[F] V)

def vec (x : ℕ) : V := E (unpack k x)

theorem vec_xor (x y : ℕ) : vec E (x ^^^ y) = vec E x + vec E y := by
  rw [vec,unpack_xor,map_add]; rfl

theorem vec_zero : vec E 0 = 0 := by rw [vec,unpack_zero,map_zero]

theorem vec_inj {x y : ℕ} (hx : x < 2^k) (hy : y < 2^k) (h : vec E x = vec E y) : x = y :=
  congrArg Fin.val ((unpack_bijective k).injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (E.injective h))

theorem vec_onto (v : V) : ∃ x < 2^k, vec E x = v := by
  obtain ⟨x,hx⟩ := (unpack_bijective k).surjective (E.symm v)
  exact ⟨x.val,x.isLt,by rw [vec]; exact (congrArg E hx).trans (E.apply_symm_apply v)⟩

def planeOf (p : ℕ × ℕ) : Submodule F V := Submodule.span F {vec E p.1,vec E p.2}

theorem mem_planeOf (p : ℕ × ℕ) (v : V) : v ∈ planeOf E p ↔
    v = 0 ∨ v = vec E p.1 ∨ v = vec E p.2 ∨ v = vec E (p.1 ^^^ p.2) := by
  rw [planeOf,Submodule.mem_span_pair,vec_xor]
  constructor
  · rintro ⟨x,y,rfl⟩
    rcases scalar_cases x with rfl | rfl <;> rcases scalar_cases y with rfl | rfl <;> simp
  · rintro (h | h | h | h)
    · exact ⟨0,0,by simp [h]⟩
    · exact ⟨1,0,by simp [h]⟩
    · exact ⟨0,1,by simp [h]⟩
    · exact ⟨1,1,by simp [h]⟩

theorem planeOf_code {p : ℕ × ℕ} (hp : p ∈ planeList k) {x : ℕ} (hx : x < 2^k) :
    vec E x ∈ planeOf E p ↔ x = 0 ∨ x = p.1 ∨ x = p.2 ∨ x = p.1 ^^^ p.2 := by
  obtain ⟨ha,hb,_⟩ := mem_planeList.mp hp
  rw [mem_planeOf]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (vec_inj E hx (Nat.two_pow_pos _) (h.trans (vec_zero E).symm))
    · exact Or.inr (Or.inl (vec_inj E hx ha h))
    · exact Or.inr (Or.inr (Or.inl (vec_inj E hx hb h)))
    · exact Or.inr (Or.inr (Or.inr (vec_inj E hx (Nat.xor_lt_two_pow ha hb) h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (vec_zero E)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem planeOf_inj {p q : ℕ × ℕ} (hp : p ∈ planeList k) (hq : q ∈ planeList k)
    (he : planeOf E p = planeOf E q) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,t⟩ := q
  obtain ⟨ha,hb,h0,h1,h2⟩ := mem_planeList.mp hp
  obtain ⟨hc,ht,g0,g1,g2⟩ := mem_planeList.mp hq
  have key {x : ℕ} (hx : x < 2^k) :
      (x = 0 ∨ x = a ∨ x = b ∨ x = a ^^^ b) ↔ (x = 0 ∨ x = c ∨ x = t ∨ x = c ^^^ t) := by
    rw [← planeOf_code E hp hx,← planeOf_code E hq hx,he]
  have k1 := (key ha).mp (Or.inr (Or.inl rfl))
  have k2 := (key hc).mpr (Or.inr (Or.inl rfl))
  have hac : a = c := by omega
  have k3 := (key hb).mp (Or.inr (Or.inr (Or.inl rfl)))
  have k4 := (key ht).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact Prod.ext hac (by change b = t; omega)

theorem planeOf_rank {p : ℕ × ℕ} (hp : p ∈ planeList k) :
    Module.finrank F (planeOf E p) = 2 := by
  obtain ⟨ha,hb,h0,h1,_⟩ := mem_planeList.mp hp
  have hi : LinearIndependent F ![vec E p.1,vec E p.2] := by
    refine LinearIndependent.pair_iff.mpr fun x y hh => ?_
    have n1 : vec E p.1 ≠ 0 := fun h => h0.ne'
      (vec_inj E ha (Nat.two_pow_pos _) (h.trans (vec_zero E).symm))
    have n2 : vec E p.2 ≠ 0 := fun h => (h0.trans h1).ne'
      (vec_inj E hb (Nat.two_pow_pos _) (h.trans (vec_zero E).symm))
    rcases scalar_cases x with rfl | rfl <;> rcases scalar_cases y with rfl | rfl
    · exact ⟨rfl,rfl⟩
    · simp [n2] at hh
    · simp [n1] at hh
    · simp only [one_smul] at hh
      have hz : vec E (p.1 ^^^ p.2) = vec E 0 := by rw [vec_xor,hh,vec_zero]
      have := xor_zero_eq (vec_inj E (Nat.xor_lt_two_pow ha hb) (Nat.two_pow_pos _) hz)
      omega
  have hr := finrank_span_eq_card hi
  rwa [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,
    Set.singleton_union,Fintype.card_fin] at hr

theorem planeOf_onto (U : Submodule F V) (hU : Module.finrank F U = 2) :
    ∃ p ∈ planeList k, planeOf E p = U := by
  classical
  have : Module.Finite F V := Module.Finite.equiv E
  have hc : Nat.card U = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := F),hU,Nat.card_zmod]; rfl
  have ex (W : Submodule F V) (hW : W < U) : ∃ x, x < 2^k ∧ vec E x ∈ U ∧ vec E x ∉ W := by
    obtain ⟨v,hv,hn⟩ := Set.exists_of_ssubset hW
    obtain ⟨x,hx,rfl⟩ := vec_onto E v
    exact ⟨x,hx,hv,hn⟩
  have hb : (⊥ : Submodule F V) < U := by
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    rw [h,finrank_bot] at hU
    omega
  let a := Nat.find (ex ⊥ hb)
  obtain ⟨ha,haU,ha0⟩ := Nat.find_spec (ex ⊥ hb)
  have hl : Submodule.span F {vec E a} < U := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr haU) fun h => ?_
    have h1 := finrank_span_singleton (K := F) (fun hz : vec E a = 0 => ha0 (by
      change vec E a ∈ (⊥ : Submodule F V)
      rw [hz]; exact Submodule.zero_mem _))
    rw [h,hU] at h1
    omega
  let b := Nat.find (ex _ hl)
  obtain ⟨hb',hbU,hbn⟩ := Nat.find_spec (ex _ hl)
  have mina {x : ℕ} (hx : x < 2^k) (hm : vec E x ∈ U) (h0 : x ≠ 0) : a ≤ x := by
    refine Nat.find_min' _ ⟨hx,hm,fun hz => h0 ?_⟩
    exact vec_inj E hx (Nat.two_pow_pos _) (((Submodule.mem_bot F).mp hz).trans (vec_zero E).symm)
  have minb {x : ℕ} (hx : x < 2^k) (hm : vec E x ∈ U) (h0 : x ≠ 0) (h1 : x ≠ a) : b ≤ x := by
    refine Nat.find_min' _ ⟨hx,hm,fun hz => ?_⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hz
    rcases scalar_cases c with rfl | rfl
    · rw [zero_smul] at hc
      exact h0 (vec_inj E hx (Nat.two_pow_pos _) (hc.symm.trans (vec_zero E).symm))
    · rw [one_smul] at hc
      exact h1 (vec_inj E hx ha hc.symm)
  have a0 : a ≠ 0 := fun h => ha0 (by
    change vec E a ∈ (⊥ : Submodule F V)
    rw [h,vec_zero]; exact Submodule.zero_mem _)
  have b0 : b ≠ 0 := fun h => hbn (by
    change vec E b ∈ _
    rw [h,vec_zero]; exact Submodule.zero_mem _)
  have ba : b ≠ a := fun h => hbn (by
    change vec E b ∈ _
    rw [h]; exact Submodule.mem_span_singleton_self _)
  have hs : a ^^^ b < 2^k := Nat.xor_lt_two_pow ha hb'
  have hsU : vec E (a ^^^ b) ∈ U := by rw [vec_xor]; exact U.add_mem haU hbU
  have s0 : a ^^^ b ≠ 0 := fun h => ba (xor_zero_eq h).symm
  have sa : a ^^^ b ≠ a := fun h => b0 (by
    have := congrArg (a ^^^ ·) h
    simpa [← Nat.xor_assoc] using this)
  have sb : a ^^^ b ≠ b := fun h => a0 (by
    have := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc] using this)
  have h1 := mina hb' hbU b0
  have h2 := minb hs hsU s0 sa
  have hp : (a,b) ∈ planeList k := mem_planeList.mpr ⟨ha,hb',by omega,by omega,by omega⟩
  refine ⟨(a,b),hp,?_⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    ((planeOf_rank E hp).trans hU.symm)
  rintro v (rfl | rfl)
  · exact haU
  · exact hbU

/-- Summen über alle Ebenen als Summen über die geordneten Codepaare. -/
theorem sum_planes [Fintype {U : Submodule F V // Module.finrank F U = 2}]
    (f : Submodule F V → ℕ) :
    ∑ U : {U : Submodule F V // Module.finrank F U = 2}, f U.val =
      ((planeList k).map fun p => f (planeOf E p)).sum := by
  classical
  rw [← List.sum_toFinset _ (planeList_nodup k)]
  symm
  refine Finset.sum_bij' (i := fun p hp => ⟨planeOf E p,planeOf_rank E (List.mem_toFinset.mp hp)⟩)
    (j := fun U _ => (planeOf_onto E U.val U.property).choose) ?_ ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_univ _
  · intro U _; exact List.mem_toFinset.mpr (planeOf_onto E U.val U.property).choose_spec.1
  · intro p hp
    have hh := (planeOf_onto E _ (planeOf_rank E (List.mem_toFinset.mp hp))).choose_spec
    exact planeOf_inj E hh.1 (List.mem_toFinset.mp hp) hh.2
  · intro U _; exact Subtype.ext (planeOf_onto E U.val U.property).choose_spec.2
  · intro p hp; rfl

#print axioms sum_planes

end Gruppen2048.Binary.Third.Support
