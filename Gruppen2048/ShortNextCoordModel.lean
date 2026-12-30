module
public import Gruppen2048.ShortNextCoord

/-! Die letzte Gerade, die Richtung der Verdopplung und die Normalform
der Wirkung ohne vorausgesetzte Wahl von Koordinaten. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}

theorem line_coords (L : AddSubgroup A) (hl : Nat.card L = 2)
    (ht : ∀ a ∈ L, a+a = 0) :
    ∃ z : ZMod 2 →+ A, Function.Injective z ∧ ∀ a, a ∈ L ↔ ∃ b, z b = a := by
  obtain ⟨u,hu,uniq⟩ := (Nat.card_eq_two_iff' (0 : L)).mp hl
  have hn : (u : A) ≠ 0 := fun h => hu (Subtype.ext h)
  let z : ZMod 2 →+ A := {
    toFun t := if t = 0 then 0 else u
    map_zero' := if_pos rfl
    map_add' := by
      intro i j
      have cases₂ : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide +kernel
      rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
        simp [show (1:ZMod 2)+1 = 0 by decide +kernel,ht u u.property] }
  have hz : z 1 = u := by simp [z]
  have cases₂ : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide +kernel
  refine ⟨z,?_,fun a => ⟨?_,?_⟩⟩
  · intro i j
    rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
      simp [hz,hn,Ne.symm hn]
  · intro ha
    by_cases h : a = 0
    · exact ⟨0,(map_zero z).trans h.symm⟩
    have e := uniq ⟨a,ha⟩ (fun k => h (congrArg Subtype.val k))
    exact ⟨1,hz.trans (congrArg Subtype.val e.symm)⟩
  · rintro ⟨b,rfl⟩
    rcases cases₂ b with rfl | rfl
    · rw [map_zero]; exact L.zero_mem
    · rw [hz]; exact u.property

theorem square_coords (L : AddSubgroup A) (z : ZMod 2 →+ A)
    (hz : ∀ a, a ∈ L ↔ ∃ b, z b = a)
    (hd : ∀ a : A, a+a ∈ L) (ht : ∀ a ∈ L, a+a = 0)
    (π : A →+ Plane) (sur : Function.Surjective π) (ker : ∀ a, π a = 0 ↔ a ∈ L) :
    ∃ (ρ : A →+ Plane) (s : Bool), Function.Surjective ρ ∧
      (∀ a, ρ a = 0 ↔ a ∈ L) ∧ ∀ a, a+a = z (bit s (ρ a).1) := by
  obtain ⟨u,hu⟩ := sur (1,0)
  obtain ⟨v,hv⟩ := sur (0,1)
  obtain ⟨p,hp⟩ := (hz _).mp (hd u)
  obtain ⟨q,hq⟩ := (hz _).mp (hd v)
  let r := rotate (decide (p ≠ 0)) (decide (q ≠ 0))
  obtain ⟨hi,hb⟩ := orient_ok (decide (p ≠ 0)) (decide (q ≠ 0))
  have inv : Function.Involutive r := hi
  refine ⟨r.comp π,decide (p ≠ 0) || decide (q ≠ 0),inv.surjective.comp sur,?_,?_⟩
  · intro a
    change r (π a) = 0 ↔ _
    rw [← map_zero r,inv.injective.eq_iff,ker]
  intro a
  let b := (π a).1.val • u + (π a).2.val • v
  have comb : ∀ w : Plane, w.1.val • ((1,0) : Plane) + w.2.val • ((0,1) : Plane) = w := by
    decide +kernel
  have hb' : a-b ∈ L := by
    rw [← ker,map_sub,sub_eq_zero]
    simp only [b,map_add,map_nsmul,hu,hv,comb]
  have h : a+a = b+b := sub_eq_zero.mp (by convert ht _ hb' using 1; abel)
  let d : A →+ A := AddMonoidHom.id A + AddMonoidHom.id A
  have scalar (w : ZMod 2) : ∀ t : ZMod 2,
      t.val • w = bit (decide (w ≠ 0)) t := by revert w; decide +kernel
  rw [h]
  change d b = z (bit _ (r (π a)).1)
  rw [← hb,← scalar p,← scalar q]
  have hpu : z p = d u := hp
  have hqv : z q = d v := hq
  simp only [b,map_add,map_nsmul,hpu,hqv]

theorem model_of_line [Finite A] (L : AddSubgroup A) (ha : Nat.card A = 8)
    (hl : Nat.card L = 2) (hd : ∀ a : A, a+a ∈ L) (hm : ∀ x a, φ x a - a ∈ L)
    (ht : ∀ a ∈ L, a+a = 0)
    (hg : ∀ a ∈ L, (∃ b, a = b+b) ∨ ∃ x b, a = φ x b - b) :
    ∃ μ ν, Nonempty (Model φ μ ν) := by
  obtain ⟨z,inj,hz⟩ := line_coords L hl ht
  obtain ⟨π,sur,ker⟩ := quotient_plane L ha hl hd
  obtain ⟨ρ,s,hρ,hk,hs⟩ := square_coords L z hz hd ht π sur ker
  let μ := (AddMonoidHom.fst _ _).comp ρ
  let ν := (AddMonoidHom.snd _ _).comp ρ
  have key (a : A) : μ a = 0 ∧ ν a = 0 ↔ a ∈ L := by
    rw [← hk]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  have mv (x : Q) (a : A) : ρ (φ x a) = ρ a := by
    rw [← sub_eq_zero,← map_sub,hk]
    exact hm x a
  have I : ShortNextRank.Inv φ μ := fun x a => congrArg Prod.fst (mv x a)
  have J : ShortNextRank.Inv φ ν := fun x a => congrArg Prod.snd (mv x a)
  refine ⟨μ,ν,⟨⟨⟨?_,I,J,?_,fun a h k => hg a ((key a).mp ⟨h,k⟩)⟩,z,inj,
    fun a => (key a).trans (hz a),s,hs⟩⟩⟩
  · intro x y
    obtain ⟨a,h⟩ := hρ (x,y)
    exact ⟨a,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro a h k
    refine ⟨ht a ((key a).mp ⟨h,k⟩),ShortNextRank.fixed_line I J ?_ a h k⟩
    intro b c hb hb' hc hc' nb nc
    obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (0 : L)).mp hl
    have eb := hu ⟨b,(key b).mp ⟨hb,hb'⟩⟩ (fun e => nb (congrArg Subtype.val e))
    have ec := hu ⟨c,(key c).mp ⟨hc,hc'⟩⟩ (fun e => nc (congrArg Subtype.val e))
    exact congrArg Subtype.val (eb.trans ec.symm)

#print axioms model_of_line
end Gruppen2048.Fifth.ShortNextForms
