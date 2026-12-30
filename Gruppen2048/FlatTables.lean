module

public import Gruppen2048.FlatTable

/-! Jeder auftretende Kern ist isomorph zu einer der vier bzw. sechzehn
explizit berechenbaren Multiplikationstabellen. -/

@[expose] public section

namespace Gruppen2048.Flat

open scoped commutatorElement

namespace Table

def short (γ l : Fin 2) : Table := ⟨4,by decide,0,γ.val,0,(0,2*l.val)⟩

def long (κ γ η l : Fin 2) : Table := ⟨8,by decide,κ.val,γ.val,η.val,(4*l.val,0)⟩

def Matches (t : Table) (H : Type) [Group H] : Prop :=
  ∃ e : t.Code ≃ H, ∀ x y, e (t.prod x y) = e x * e y

variable {G : Type} [Group G] {w r : G}

theorem inv_cube (hr : r^4 = 1) : r^3 = r⁻¹ := by
  apply mul_right_cancel (b := r)
  rw [← pow_succ,hr,inv_mul_cancel]

theorem switch (k : ℕ) (hc : ⁅w,r⁆ = w^k) (hh : ⁅w,r⁆^2 = 1) :
    r*w = w*w^k*r := by
  have he : ⁅w,r⁆ = ⁅r,w⁆ := by
    rw [← commutatorElement_inv w r]
    exact eq_inv_of_mul_eq_one_left (by rw [← sq,hh])
  rw [((Commute.refl w).pow_right k).eq,← hc,he,commutatorElement_def]
  group

end Table

namespace Frame

open Table

variable {G : Type} [Group G] [Finite G]

theorem table3 (p : Frame G 5) : ∃ γ l, (short γ l).Laws p.w p.r p.z := by
  obtain ⟨γ,l,hw,hr,hc,hw',hr',hz⟩ := p.three
  refine ⟨γ,l,hw,hr,?_,?_,by rw [inv_cube hr,hw'],?_,?_⟩
  · simp [short,hc.eq]
  · simp [short]
  · simp [short,hr',inv_cube hr]
  · simp [short,eval,hz,pow_mul]

theorem table4 (p : Frame G 6) : ∃ κ γ η l, (long κ γ η l).Laws p.w p.r p.z := by
  obtain ⟨κ,γ,η,l,hw,hr,hc,hw',hr',hz⟩ := p.four
  refine ⟨κ,γ,η,l,hw,hr,?_,?_,by rw [inv_cube hr,hw'],?_,?_⟩
  · exact Table.switch _ (by rw [hc,pow_mul]; rfl) (p.top_sq p.deep)
  · change Commute (p.w^(4*κ.val)) p.r
    rw [pow_mul,← hc]
    exact p.top_comm p.deep _
  · rw [inv_cube hr]
    exact hr'
  · simp [long,eval,hz,pow_mul]

theorem matches3 (p : Frame G 5) (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    ∃ γ l, (short γ l).Matches p.core := by
  obtain ⟨γ,l,h⟩ := p.table3
  exact ⟨γ,l,p.normalForm he,fun x y => Subtype.ext (h.read_prod x y)⟩

theorem matches4 (p : Frame G 6) (he : Nat.card (series G 1) = Nat.card (series G 2) * 4) :
    ∃ κ γ η l, (long κ γ η l).Matches p.core := by
  obtain ⟨κ,γ,η,l,h⟩ := p.table4
  exact ⟨κ,γ,η,l,p.normalForm he,fun x y => Subtype.ext (h.read_prod x y)⟩

end Frame
end Gruppen2048.Flat
