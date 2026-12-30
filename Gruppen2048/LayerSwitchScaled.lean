module

public import Gruppen2048.LayerSwitchCatalog
public import Gruppen2048.LayerSwitchRooms
public import Gruppen2048.LayerSwitchTotal

/-! Jeder einzelne Stabilisatorbeitrag lässt sich auf die neuen freien
Zeilen ziehen. Ein Nachweis der gemeinsamen ungemittelten Punktzahl
reicht zum Einsetzen der getesteten Systeme. -/
@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch.Mark

open Third Third.Wide
open scoped Classical
variable {d e h w : ℕ} {s : Family d e} (m : Mark s)

theorem exact_division (h : ℕ) :
    m.points h = Nat.card (H m) * m.value h := by
  let k (U : Rooms m h) := key (m.frame U)
  let I := ↥(Set.range k)
  let q (U : Rooms m h) : I := ⟨k U,U,rfl⟩
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (Rooms m h)
  let := Fintype.ofFinite (H m)
  have he : Function.Surjective q := by
    rintro ⟨_,U,rfl⟩
    exact ⟨U,rfl⟩
  have hsurr := he
  choose r hr using hsurr
  let v (i : I) := Tall.fee (m.frame (r i))
  have hs : m.points h = Nat.card (H m) * ∑ i, v i :=
    balance m q (fun _ _ => Subtype.ext_iff) he v
      (fun U => same_fee (congrArg (fun y : I => y.val) (hr (q U)).symm))
  rw [value_eq m hs,hs]

theorem from_data {a : MarkData} {n : ℕ} (ht : a.test n = true)
    (ho : Nat.card (H m) = a.order)
    (hp : a.points = 2^a.shiftBits * m.points h) : m.value h = n := by
  obtain ⟨hd,_,he⟩ := MarkData.correct ht
  apply value_eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a.shiftBits)
  rw [← hp,he,MarkData.divisor,ho,mul_comm a.order,mul_assoc]

variable (P : H m)
noncomputable def middle : First e := P.property.choose
theorem compatible : ∀ x, middle m P (quad s x) = quad s (P.val x) :=
  P.property.choose_spec.choose

noncomputable def action := solveMove P.val (middle m P) (compatible m P)

theorem invariant : m.val.core.map (action m P).toLinearMap = m.val.core := by
  have he := Tensor.core_pull (compatible m P) m.val
  rw [show Tensor.pull P.val (middle m P) (compatible m P) m.val = m.val from
    P.property.choose_spec.choose_spec] at he
  exact he.symm

theorem stable_iff (U : Rooms m h) : P.val ∈ stab (m.frame U) ↔
    U.val.val.map (action m P).toLinearMap = U.val.val := by
  exact (Flags.link_iff ⟨m,U⟩ ⟨m,U⟩ _ _ (compatible m P)).trans
    (and_iff_right P.property.choose_spec.choose_spec)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
theorem fixed_rows [Fintype (Vec w ≃ₗ[F] Vec w)] [Fintype (Rows.Family (Vec w) (Rooms.W m))]
    [Fintype (Rooms m h)] [Fintype (Rows.Space (Vec w) (Rooms.W m))]
    (hw : w + Module.finrank F m.val.core = h) :
    Nat.card (Vec w ≃ₗ[F] Vec w) *
      (∑ U : Rooms m h, Tall.counts (m.frame U) P.val) =
    ∑ R : Vec w ≃ₗ[F] Vec w, ∑ f : Rows.Family (Vec w) (Rooms.W m),
      if Rows.change f R = Rows.act (Rooms.quotient m (action m P) (invariant m P)) f then
        Tall.counts (m.frame ((Rooms.lower m hw).symm (Rows.spanOf f))) P.val else 0 := by
  rw [← Rooms.fixed m (action m P) hw (invariant m P) (fun U => Tall.counts (m.frame U) P.val)]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  split
  · rfl
  · rename_i hn
    exact dite_eq_right (mt (stable_iff m P U).mp hn)

#print axioms exact_division
#print axioms from_data
#print axioms fixed_rows
end Gruppen2048.Binary.Fourth.Layer.Switch.Mark
