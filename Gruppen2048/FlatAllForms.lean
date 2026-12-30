module

public import Gruppen2048.FlatCoordinates

/-! Jeder Punkt der quadratischen Faser liefert wieder eine Gruppe
desselben Profils in Fall II. Die Änderung des Faktorensystems ist
modulo dem letzten Reihenglied unsichtbar und auf N trivial. -/

@[expose] public section

namespace Gruppen2048.Flat

open Binary Chain PC

variable {G : Type} [Group G] [Finite G] {d h : ℕ}

omit [Finite G] in
theorem Shape.plane_size (s : Shape G (d+1) 2 (h+1)) :
    Nat.card (series G 1) = Nat.card (series G 2) * 4 := by
  rw [s.size,s.size]
  simp [layers,pow_add,mul_comm]

namespace Frame

variable (p : Frame G (h+5)) (c : Chart p.core d) (q : Factor c.action)

noncomputable def coords : q.Model ≃ G :=
  Equiv.trans (show q.Model ≃ c.factor.Model from
    ⟨fun x => ⟨x.a,x.v⟩,fun x => ⟨x.a,x.v⟩,fun _ => rfl,fun _ => rfl⟩) c.iso.toEquiv

omit [Finite G] in
theorem coords_val (x : q.Model) : p.coords c q x = x.a.val * c.s x.v := rfl

omit [Finite G] in
theorem coords_sq {x : q.Model} (hx : p.coords c q x ∈ p.core) :
    p.coords c q (x^2) = p.coords c q x ^ 2 := by
  have hh : Multiplicative.ofAdd x.v = (1 : V d) :=
    (c.proj_decode ⟨x.a,x.v⟩).symm.trans (c.member.mp hx)
  have hv : x.v = 0 := Multiplicative.ofAdd.injective hh
  simp [sq,coords_val,hv,c.zero,q.left,q.zero]

noncomputable def parentMap (s : Shape G (d+1) 2 (h+1)) :
    q.Model →* G ⧸ series G (h+4) where
  toFun x := QuotientGroup.mk' _ (p.coords c q x)
  map_one' := by
    change QuotientGroup.mk' _ (1 * c.s 0) = 1
    rw [c.zero,one_mul,map_one]
  map_mul' x y := by
    let π := QuotientGroup.mk' (series G (h+4))
    have same (u v) : π (q.f u v).val = π (c.factor.f u v).val := by
      obtain ⟨b⟩ := p.centre s.plane_size
      obtain ⟨a,_,ha⟩ := c.factor.difference q b
      have ht : (b.bit (a u v)).val ∈ series G (h+4) :=
        (p.central_iff s.plane_size (b.bit (a u v)).property).mp (fun z hz =>
          congrArg Subtype.val (b.central _ ⟨z,hz⟩).eq)
      have he : π (b.bit (a u v)).val = 1 := (QuotientGroup.eq_one_iff _).mpr ht
      rw [ha,Subgroup.coe_mul,map_mul,he,mul_one]
    let r : c.factor.Model := ⟨x.a,x.v⟩
    let t : c.factor.Model := ⟨y.a,y.v⟩
    change π (p.coords c q (x*y)) = π (c.iso r) * π (c.iso t)
    rw [← map_mul,← map_mul]
    change π (p.coords c q (x*y)) = π ((r*t).a.val * c.s (r*t).v)
    simp only [coords_val,Factor.Model.mul_a,Factor.Model.mul_v,Subgroup.coe_mul,map_mul,same]
    rfl

theorem all_forms (s : Shape G (d+1) 2 (h+1)) :
    Shape q.Model (d+1) 2 (h+1) := by
  let e := p.coords c q
  let : Finite q.Model := Finite.of_equiv G e.symm
  let f := p.parentMap c q s
  let g := QuotientGroup.mk' (series G (h+4))
  have hg := QuotientGroup.mk'_surjective (series G (h+4))
  have hf : Function.Surjective f := hg.comp e.surjective
  have hk : Nat.card f.ker = 2 := by
    have hc := Subgroup.card_ker_mul_card_range f
    rw [MonoidHom.range_eq_top.mpr hf,Subgroup.card_top,Nat.card_congr e,
      (series G (h+4)).card_eq_card_quotient_mul_card_subgroup,
      show Nat.card (series G (h+4)) = 2 from p.top_card,mul_comm _ 2] at hc
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  have hs : Shape (G ⧸ series G (h+4)) (d+1) 2 h := by
    rw [← layers_length (d := d+1) (e := 2)]
    exact s.parent
  obtain ⟨u,hu⟩ := hs.test
  have hm := hu.1
  rw [← series_map f hf] at hm
  obtain ⟨x,hx,he⟩ := hm
  have hx' : e x ∈ series G (h+2) :=
    (ThirdSingle.mem_map_iff (series_antitone (by omega : h+2 ≤ h+4)) _).mp (he.symm ▸ hu.1)
  have hn := (hs.square g hg (by rw [QuotientGroup.ker_mk']; exact p.top_card)
    hu hx' he).mp s
  apply (hs.square f hf hk hu hx he).mpr
  intro hh
  have ha := p.coords_sq c q (x := x) (p.core_le
    (series_antitone (by omega : 1 ≤ h+2) hx'))
  rw [hh] at ha
  apply hn
  change p.coords c q x ^ 2 = 1
  rw [← ha]
  change 1 * c.s 0 = 1
  rw [c.zero,one_mul]

end Frame
end Gruppen2048.Flat
