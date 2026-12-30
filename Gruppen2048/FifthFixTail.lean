module

public import Gruppen2048.FifthPc
public import Gruppen2048.FifthFix

/-! Fixklassen in einer Untergruppe, abgelesen an den Relatorwerten.
Für S zwischen den Rändern und den Kozykeln gilt
  |{c ∈ S/B : g c = c}| · |τ((g-1)S + B)| = |τ(S)|,
wobei τ die endlich vielen Relatorwerte sind. S muss unter g nicht stabil sein. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

theorem card_range_mul {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    Nat.card f.range * Nat.card f.ker = Nat.card M := by
  have h := f.ker.card_mul_index
  rwa [AddSubgroup.index_ker,mul_comm] at h

theorem card_map_mul {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (H : AddSubgroup M) (h : f.ker ≤ H) :
    Nat.card (H.map f) * Nat.card f.ker = Nat.card H := by
  have h1 := card_range_mul (f.comp H.subtype)
  have hr : (f.comp H.subtype).range = H.map f := by
    rw [AddMonoidHom.range_eq_map,← AddSubgroup.map_map,← AddMonoidHom.range_eq_map,
      AddSubgroup.range_subtype]
  have hk : (f.comp H.subtype).ker = f.ker.addSubgroupOf H := rfl
  rwa [hr,hk,Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv] at h1

theorem fixed_sub {M N : Type*} [AddCommGroup M] [Finite M] [AddCommGroup N]
    (B S : AddSubgroup M) (hBS : B ≤ S) (T : M →+ M) (hB : B ≤ B.comap T)
    (τ : M →+ N) (hτ : τ.ker ≤ B) :
    Nat.card {c : M ⧸ B // c ∈ S.map (QuotientAddGroup.mk' B) ∧
        QuotientAddGroup.map B B T hB c = c} *
      Nat.card ((S.map (T - AddMonoidHom.id M) ⊔ B).map τ) = Nat.card (S.map τ) := by
  set D := T - AddMonoidHom.id M
  set q := QuotientAddGroup.mk' B
  have hq : q.ker = B := QuotientAddGroup.ker_mk' B
  have zero {b : M} (hb : b ∈ B) : q b = 0 := (QuotientAddGroup.eq_zero_iff b).mpr hb
  let K : AddSubgroup M := S ⊓ (q.comp D).ker
  have hBK : B ≤ K := fun b hb => ⟨hBS hb,by
    change q (T b - b) = 0
    exact zero (sub_mem (hB hb) hb)⟩
  -- Fixklassen sind das Bild von K
  have h1 : Nat.card {c : M ⧸ B // c ∈ S.map q ∧ QuotientAddGroup.map B B T hB c = c} =
      Nat.card (K.map q) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,hc⟩
      refine ⟨s,⟨hs,?_⟩,rfl⟩
      change q (T s - s) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hc
    · rintro ⟨s,⟨hs,hk⟩,rfl⟩
      refine ⟨⟨s,hs,rfl⟩,?_⟩
      have hk' : q (T s - s) = 0 := hk
      rw [map_sub] at hk'
      exact sub_eq_zero.mp hk'
  have h2 := card_map_mul q K (hq.le.trans hBK)
  have h3 := card_map_mul q (S.map D ⊔ B) (hq.le.trans le_sup_right)
  have h4 := card_range_mul ((q.comp D).comp S.subtype)
  have hr : ((q.comp D).comp S.subtype).range = (S.map D ⊔ B).map q := by
    have hz : B.map q = ⊥ := (AddSubgroup.map_eq_bot_iff B).mpr hq.ge
    rw [AddSubgroup.map_sup,hz,sup_bot_eq,AddMonoidHom.range_eq_map,← AddSubgroup.map_map,
      ← AddMonoidHom.range_eq_map,AddSubgroup.range_subtype,AddSubgroup.map_map]
  have hk : Nat.card ((q.comp D).comp S.subtype).ker = Nat.card K := by
    refine Nat.card_congr ⟨fun s => ⟨s.val.val,s.val.property,s.property⟩,
      fun s => ⟨⟨s.val,s.property.1⟩,s.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  have h5 := card_map_mul τ (S.map D ⊔ B) (hτ.trans le_sup_right)
  have h6 := card_map_mul τ S (hτ.trans hBS)
  rw [hq] at h2 h3
  rw [hr,hk] at h4
  have pB : 0 < Nat.card B := Nat.card_pos
  have pk : 0 < Nat.card τ.ker := Nat.card_pos
  rw [h1]
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pB pk)
  calc _ = (Nat.card (K.map q) * Nat.card B) *
        (Nat.card ((S.map D ⊔ B).map τ) * Nat.card τ.ker) := by ring
    _ = Nat.card ((S.map D ⊔ B).map q) * Nat.card K * Nat.card B := by rw [h2,h5,← h3]; ring
    _ = _ := by rw [h4,← h6]; ring

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

def moveHom (g : pairs φ) : cocycles φ →+ cocycles φ where
  toFun f := g • f
  map_zero' := smul_zero g
  map_add' := smul_add g

/-- Fixklassen eines Paares in S, gezählt durch zwei Ordnungen von Relatorwerten. -/
theorem fixed_tails [Finite Q] [Finite A] {ι J : Type} {q : ι → Q} {r : J → FreeGroup ι}
    (hp : Presents q r) (g : pairs φ) (S : AddSubgroup (cocycles φ)) (hS : edges φ ≤ S) :
    Nat.card {c : Classes φ // c ∈ S.map (QuotientAddGroup.mk' (edges φ)) ∧ c ∈ fixedClasses g} *
      Nat.card ((S.map (moveHom g - AddMonoidHom.id _) ⊔ edges φ).map (tails q r)) =
      Nat.card (S.map (tails q r)) := by
  have h := fixed_sub (edges φ) S hS (moveHom g) (fun _ hf => move_edges g hf) (tails q r)
    (fun f hf => edge_of_tails q r hp hf)
  rw [← h]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => and_congr Iff.rfl (mem_fixed g c))

end Gruppen2048.Fifth
