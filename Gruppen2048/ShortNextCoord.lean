module
public import Gruppen2048.ShortNextFormsParam

/-! Die beiden Hauptkoordinaten des Kerns. Eine nulltreue Bijektion
zwischen elementar abelschen Vierergruppen ist bereits additiv. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
abbrev Plane := ZMod 2 × ZMod 2

theorem plane_of_four {V : Type} [AddCommGroup V] [Finite V]
    (hc : Nat.card V = 4) (ht : ∀ v : V, v + v = 0) : Nonempty (V ≃+ Plane) := by
  classical
  letI := Fintype.ofFinite V
  have he : Fintype.card V = Fintype.card Plane := by
    rw [← Nat.card_eq_fintype_card,hc]
    decide +kernel
  let e := Fintype.equivOfCardEq he
  let f : V ≃ Plane := e.trans (Equiv.subRight (e 0))
  have hz : f 0 = 0 := sub_self (e 0)
  have last : ∀ x y z : Plane, x ≠ 0 → y ≠ 0 → x ≠ y →
      z ≠ 0 → z ≠ x → z ≠ y → z = x + y := by decide +kernel
  refine ⟨{ f with map_add' := ?_ }⟩
  intro x y
  change f (x+y) = f x + f y
  by_cases hx : x = 0
  · rw [hx,zero_add,hz,zero_add]
  by_cases hy : y = 0
  · rw [hy,add_zero,hz,add_zero]
  by_cases heq : x = y
  · rw [heq,ht,hz]
    exact (show ∀ z : Plane, z + z = 0 by decide +kernel) (f y) |>.symm
  have nonzero (v : V) (hv : v ≠ 0) : f v ≠ 0 := fun h => hv (f.injective (h.trans hz.symm))
  exact last _ _ _ (nonzero x hx) (nonzero y hy) (mt (fun h => f.injective h) heq)
    (nonzero _ (fun h => heq (add_left_cancel (h.trans (ht x).symm) |>.symm)))
    (mt (fun h => f.injective h) (fun h => hy (add_left_cancel (h.trans (add_zero x).symm))))
    (mt (fun h => f.injective h) (fun h => hx (add_right_cancel (h.trans (zero_add y).symm))))

variable {A : Type} [AddCommGroup A] [Finite A]

theorem quotient_plane (L : AddSubgroup A) (ha : Nat.card A = 8) (hl : Nat.card L = 2)
    (hd : ∀ a : A, a+a ∈ L) :
    ∃ π : A →+ Plane, Function.Surjective π ∧ ∀ a, π a = 0 ↔ a ∈ L := by
  have h := L.card_eq_card_quotient_mul_card_addSubgroup
  rw [ha,hl] at h
  let q := QuotientAddGroup.mk' L
  have ker (a : A) : q a = 0 ↔ a ∈ L := QuotientAddGroup.eq_zero_iff a
  have sur : Function.Surjective q := QuotientAddGroup.mk'_surjective L
  obtain ⟨e⟩ := plane_of_four (V := A ⧸ L) (by omega) (by
    intro x
    obtain ⟨a,rfl⟩ := sur x
    rw [← map_add,ker]
    exact hd a)
  refine ⟨e.toAddMonoidHom.comp q, e.surjective.comp sur, fun a => ?_⟩
  change e (q a) = 0 ↔ _
  rw [← map_zero e,e.injective.eq_iff,ker]

def orient (p q : Bool) (x : Plane) : Plane :=
  if p then (x.1 + bit q x.2,x.2) else if q then (x.2,x.1) else x

def rotate (p q : Bool) : Plane →+ Plane where
  toFun := orient p q
  map_zero' := by revert p q; decide +kernel
  map_add' := by revert p q; decide +kernel

theorem orient_ok (p q : Bool) :
    (∀ x, rotate p q (rotate p q x) = x) ∧
    ∀ x, bit p x.1 + bit q x.2 = bit (p || q) (rotate p q x).1 := by
  revert p q
  decide +kernel

#print axioms plane_of_four
#print axioms quotient_plane
#print axioms orient_ok
end Gruppen2048.Fifth.ShortNextForms
