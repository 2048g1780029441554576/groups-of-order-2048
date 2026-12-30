module

public import Gruppen2048.CubicShape
public import Gruppen2048.PcLastLayer
public import Gruppen2048.ThirdSingleDeep

/-! Die Daten einer beliebigen dreistufigen Gruppe. Das Elternobjekt
wird durch die Klassifikation der zweistufigen Gruppen identifiziert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {G : Type} [Group G] {d e h : ℕ} {s : Family d e}

structure Frame (G : Type) [Group G] (s : Family d e) (h : ℕ) where
  stop : series G 3 = ⊥
  parent : (G ⧸ series G 2) ≃* Twist s
  last : V h ≃* series G 2

theorem frame_exists [Finite G] (hg : PC.HasShape G [d,e,h]) :
    ∃ s : Family d e, Nonempty (Frame G s h) := by
  have hp : PC.HasShape (G ⧸ series G 2) [d,e] :=
    PC.HasShape.layer_parent (p := [d,e]) (k := h) hg
  obtain ⟨s,⟨a⟩⟩ := PC.twist_complete_shape hp
  have he : series G 3 = ⊥ := hg.series_eq_bot le_rfl
  have hk : Nat.card (series G 2) = 2^h := (hg 2).trans (by simp)
  obtain ⟨b⟩ := elementary_iso ((vector_card h).trans hk.symm)
    vector_sq (series_last_elementary (i := 2) he).2.2.2
  exact ⟨s,⟨⟨he,a,b⟩⟩⟩

namespace Frame

variable (A : Frame G s h)

def q : G →* Twist s := A.parent.toMonoidHom.comp (QuotientGroup.mk' _)

theorem onto : Function.Surjective A.q :=
  A.parent.surjective.comp (QuotientGroup.mk'_surjective _)

theorem q_eq (g : G) : A.q g = 1 ↔ g ∈ series G 2 := by
  change A.parent (QuotientGroup.mk' _ g) = 1 ↔ _
  rw [← map_one A.parent,A.parent.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

def point (g : G) : Vec d := (A.q g).2

theorem point_mul (a b : G) : A.point (a*b) = A.point a + A.point b := by
  rw [point,map_mul]; rfl

theorem point_onto : Function.Surjective A.point := by
  intro x
  obtain ⟨a,ha⟩ := A.onto (0,x)
  exact ⟨a,congrArg (fun z : Twist s => z.2) ha⟩

theorem twist_mem_first (a : Twist s) : a ∈ series (Twist s) 1 ↔ a.2 = 0 := by
  constructor
  · intro ha
    rw [series_one_eq] at ha
    induction ha using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨x,rfl⟩ := h
      exact congrArg (fun z : Twist s => z.2) (twist_square s x)
    | one => rfl
    | mul x y _ _ hx hy =>
      change x.2 + y.2 = 0
      rw [hx,hy,zero_add]
    | inv _ _ hx => exact hx
  · rintro ha
    have hh : a = firstFactor s a.1 := Prod.ext rfl ha
    rw [hh]
    have hv : a.1 ∈ AddSubgroup.closure (Set.range (quad s)) := by
      rw [quad_span]; exact AddSubgroup.mem_top _
    generalize a.1 = w at hv ⊢
    induction hv using AddSubgroup.closure_induction with
    | mem v h =>
      obtain ⟨x,rfl⟩ := h
      rw [series_one_eq]
      exact Subgroup.subset_closure ⟨(0,x),(twist_square s (0,x)).symm⟩
    | zero => exact (series (Twist s) 1).one_mem
    | add a b _ _ ha hb =>
      have he : firstFactor s (a+b) = firstFactor s a * firstFactor s b := by
        change (a+b,(0 : Vec d)) = (a+b+cross s 0 0,0+0)
        simp [cross]
      rw [he]
      exact (series (Twist s) 1).mul_mem ha hb
    | neg a _ ha => rwa [neg_eq_of_add_eq_zero_left (twice a)]

theorem point_eq (g : G) : A.point g = 0 ↔ g ∈ series G 1 := by
  rw [point,← twist_mem_first,← series_iso A.parent]
  change A.parent.toMonoidHom (QuotientGroup.mk' _ g) ∈ _ ↔ _
  rw [Subgroup.mem_map_equiv]
  change A.parent.symm (A.parent (QuotientGroup.mk' _ g)) ∈ _ ↔ _
  rw [A.parent.symm_apply_apply]
  exact ThirdSingle.mem_map_iff (series_antitone (G := G) (show 1 ≤ 2 by decide)) g

include A in
theorem middle_comm : IsMulCommutative (series G 1) := by
  exact ⟨⟨fun a b => Subtype.ext (LastPair.commute (i := 1) A.stop le_rfl a b).eq⟩⟩

end Frame

end Gruppen2048.Binary.Third
