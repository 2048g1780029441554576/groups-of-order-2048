module

public import Gruppen2048.LayerSwitchMass

/-! Der fertige Rahmenkatalog reicht als Zeuge für die Vollständigkeit
der Markenbahnen. Es genügt, jedem Rahmen eine Bahn zuzuweisen und
die Trennung der gewählten Marken nachzuweisen. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide
open scoped Classical
variable {d e h : ℕ} {s : Family d e} {I J : Type}

namespace Mark
variable (m : Mark s)

noncomputable def points (h : ℕ) :=
  let := Fintype.ofFinite (H m)
  let := Fintype.ofFinite (Rooms m h)
  ∑ P : H m, ∑ U : Rooms m h, Tall.counts (frame m U) P.val

noncomputable def value (h : ℕ) := m.points h / Nat.card (H m)

theorem value_eq {n : ℕ} (he : m.points h = Nat.card (H m) * n) : m.value h = n := by
  rw [value,he,Nat.mul_div_cancel_left _ (Nat.card_pos (α := H m))]
end Mark

structure Catalog (a : I → Frame d e h 1) (M : J → Mark s) (j : I → J) : Prop where
  sep : Orb.Separate a
  over : Orb.Over a s
  assign : ∀ i, ∃ U : Rooms (M (j i)) h, key ((M (j i)).frame U) = key (a i)
  apart : ∀ i k P, (M i).carries (M k) P → i = k

namespace Catalog
variable {a : I → Frame d e h 1} {M : J → Mark s} {j : I → J} (C : Catalog a M j)
include C

theorem covers (m : Mark s) (U : Rooms m h) :
    ∃! k, ∃ P, (M k).carries m P := by
  obtain ⟨i,P,hl⟩ := C.over U.val (m.frame U).2
  obtain ⟨V',he⟩ := C.assign i
  obtain ⟨R,hr⟩ := key_eq.mp he
  have hh : Link ((M (j i)).frame V') (m.frame U) (P⁻¹*R) := hr.trans hl.symm
  refine ⟨j i,⟨_,Mark.of_link hh⟩,?_⟩
  rintro k ⟨T,ht⟩
  obtain ⟨W,hw,_⟩ := Mark.pullback ht U
  exact C.apart k (j i) _ (Mark.of_link (hw.trans hh.symm))

theorem belongs (k : J) (i : I) (U : Rooms (M k) h)
    (hu : key ((M k).frame U) = key (a i)) : j i = k := by
  obtain ⟨V',he⟩ := C.assign i
  obtain ⟨P,hP⟩ := key_eq.mp (he.trans hu.symm)
  exact C.apart _ _ P (Mark.of_link hP)

theorem locate (k : J) (U : Rooms (M k) h) :
    ∃ i : {i // j i = k}, key ((M k).frame U) = key (a i.val) := by
  obtain ⟨i,P,hl⟩ := C.over U.val ((M k).frame U).2
  have he : key ((M k).frame U) = key (a i) := key_eq.mpr ⟨P,hl⟩
  exact ⟨⟨i,C.belongs k i U he⟩,he⟩

theorem mark_sum [Fintype I] (k : J) :
    (M k).value h = ∑ i : {i // j i = k}, Tall.fee (a i.val) := by
  choose q hq using C.locate k
  have hb (U V') : q U = q V' ↔ key ((M k).frame U) = key ((M k).frame V') := by
    rw [hq U,hq V']
    refine ⟨fun he => by rw [he],fun he => ?_⟩
    obtain ⟨P,hP⟩ := key_eq.mp he
    exact Subtype.ext (C.sep _ _ P hP)
  have hs : Function.Surjective q := by
    rintro ⟨i,rfl⟩
    obtain ⟨U,hu⟩ := C.assign i
    obtain ⟨P,hP⟩ := key_eq.mp ((hq U).symm.trans hu)
    exact ⟨U,Subtype.ext (C.sep _ _ P hP)⟩
  let := Fintype.ofFinite (Mark.H (M k))
  let := Fintype.ofFinite (Rooms (M k) h)
  exact Mark.value_eq _ (Mark.balance _ q hb hs (fun i => Tall.fee (a i.val))
    (fun U => same_fee (hq U)))

theorem sum [Fintype I] [Fintype J] :
    (∑ i, Tall.fee (a i)) = ∑ k, (M k).value h := by
  rw [← Fintype.sum_fiberwise j]
  exact Finset.sum_congr rfl fun k _ => (C.mark_sum k).symm

theorem amount [Fintype I] [Fintype J] (v : J → ℕ)
    (hv : ∀ k, (M k).points h = Nat.card (Mark.H (M k)) * v k) :
    (∑ i, Tall.fee (a i)) = ∑ k, v k :=
  C.sum.trans (Finset.sum_congr rfl fun k _ => Mark.value_eq _ (hv k))

#print axioms covers
#print axioms mark_sum
#print axioms amount
end Catalog
end Gruppen2048.Binary.Fourth.Layer.Switch
