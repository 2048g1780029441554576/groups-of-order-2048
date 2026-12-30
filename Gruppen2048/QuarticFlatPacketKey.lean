module

public import Gruppen2048.QuarticFlatPacketLift

/-! Linear tests on the packet determine its stratum, stability and weight. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Packet

open Third Third.Pairing Base Code

variable {d : ℕ} (u v : Packet d) (g : BasisChange d)

noncomputable def key : Strata d 3 := u.realize.choose_spec.choose.key

def Stable : Prop :=
  pullForm g u.C = u.C ∧ (∀ l ∈ u.J, pullForm g l ∈ u.J) ∧
  changeCoeffs g 1 u.q - u.q ∈ u.lower ∧
  (pullForm g u.n = u.n ∨ pullForm g u.n = u.n + u.C) ∧ changeCoeffs g 1 u.p = u.p

def space : Submodule F (Coeffs d) :=
  (LinearMap.range (pureLinear u.C) ⊔
    LinearMap.range (if u.s = 0 then pureLinear u.n else lineLinear u.n)) ⊔ Submodule.span F {u.q}

noncomputable def weight : ℕ :=
  2 ^ Module.finrank F (Coeffs d ⧸ (u.space ⊔ LinearMap.range (changeCoeffs g 1 - LinearMap.id)))

theorem key_of {a : Base d 3} (b : Pattern a) : b.packet.key = b.key := by
  let c := b.packet.realize.choose_spec.choose
  have he : c.packet = b.packet := b.packet.realize.choose_spec.choose_spec
  apply Pattern.key_flags.mpr
  have hc : b.packet.realize.choose.C = a.C := congrArg Packet.C he
  have hp : c.plane = b.plane := congrArg Packet.J he
  have hq : c.row = b.row := congrArg Packet.q he
  have hn : c.n = b.n := congrArg Packet.n he
  have hd : c.decoration = b.decoration := congrArg Packet.p he
  change Pattern.Flags c b 1
  exact ⟨hc,fun l hl => hp ▸ hl,by rw [change_trivial,hq,sub_self]; exact zero_mem _,
    Or.inl hn,by rw [change_trivial,hd]⟩

theorem same :
    u.key = v.key ↔ u.C = v.C ∧ u.J = v.J ∧ u.q - v.q ∈ v.lower ∧
      (u.n = v.n ∨ u.n = v.n + v.C) ∧ u.p = v.p := by
  obtain ⟨a,b,rfl⟩ := u.realize
  obtain ⟨a',b',rfl⟩ := v.realize
  rw [key_of,key_of,Pattern.key_flags]
  have hl : b'.packet.lower = b'.lower := b'.lower_eq
  rw [hl]
  constructor
  · intro h
    have hh : b.plane ≤ b'.plane := fun x hx => h.plane _ hx
    have he := Submodule.eq_of_le_of_finrank_eq hh
      ((b.plane_two rfl).trans (b'.plane_two rfl).symm)
    exact ⟨h.char,he,(by change b.row - b'.row ∈ b'.lower; simpa only [change_trivial] using h.row),h.mark,
      (by change b.decoration = b'.decoration; simpa only [change_trivial] using h.decoration)⟩
  rintro ⟨hc,hp,hq,hn,hd⟩
  change b.plane = b'.plane at hp
  exact ⟨hc,fun l h => hp ▸ h,by rw [change_trivial]; exact hq,hn,by rw [change_trivial]; exact hd⟩

theorem hit : u.Stable g ↔ u.key ∈ Set.range (fun x : FixedSheets g => stratum x.val) := by
  obtain ⟨a,b,rfl⟩ := u.realize
  rw [key_of,Pattern.key_hit,← Pattern.fixed_iff_stable rfl,Pattern.fixed_flags,Stable,
    show b.packet.lower = b.lower from b.lower_eq]
  exact ⟨fun ⟨hc,hp,hq,hn,hd⟩ => ⟨hc,hp,hq,hn,hd⟩,
    fun h => ⟨h.char,h.plane,h.row,h.mark,h.decoration⟩⟩

theorem weight_eq (c : Occupied g) (hc : u.key = c.val) :
    u.weight g = Nat.card {x : FixedSheets g // locate x = c} := by
  obtain ⟨a,b,rfl⟩ := u.realize
  rw [key_of] at hc
  obtain ⟨B,hB⟩ := (b.key_hit g).mp (hc.symm ▸ c.property)
  let z : StableData g := ⟨⟨a,b⟩,B,hB⟩
  have he : c = z.place := Subtype.ext hc.symm
  rw [he,z.contribution]
  rfl

end Gruppen2048.Binary.Fourth.Flat.Packet
