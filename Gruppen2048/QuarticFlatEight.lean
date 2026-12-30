module

public import Gruppen2048.QuarticFlatPacketKey

/-! Exactly four representatives of the quadratic row and two of the radical mark. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Packet

open Third Third.Pairing Base Code

variable {d : ℕ} (u : Packet d)

theorem flag_eq {v : Packet d} (h : v.key = u.key) : v.s = u.s := by
  obtain ⟨a,b,rfl⟩ := v.realize
  obtain ⟨a',b',rfl⟩ := u.realize
  rw [key_of,key_of,Pattern.key_eq] at h
  obtain ⟨B,hB⟩ := h
  exact hB.flag

theorem lower_zero (z : u.lower) (x) (hx : u.C x = 0) : Scalar.value z.val x = 0 := by
  obtain ⟨l,_,hl⟩ := z.property
  rw [← hl,Scalar.pure,hx,zero_mul]

def rep (z : u.lower) (i : F) : Packet d where
  C := u.C
  nz := u.nz
  J := u.J
  dim := u.dim
  q := u.q + z.val
  outside := fun h => u.outside (by
    have hh := u.lower.sub_mem h z.property
    rwa [add_sub_cancel_right] at hh)
  p := u.p
  s := u.s
  inside := by
    rw [smul_add,← sub_sub]
    exact u.lower.sub_mem u.inside (u.lower.smul_mem _ z.property)
  n := u.n + i • u.C
  allowed := by
    have hq (x) (hx : u.C x = 0) : Scalar.value (u.q + z.val) x = Scalar.value u.q x := by
      rw [Scalar.add,u.lower_zero z x hx,add_zero]
    have hn (x) (hx : u.C x = 0) : (u.n + i • u.C) x = u.n x := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,hx,smul_zero,add_zero]
    rcases u.allowed with ⟨hs,h|h⟩|⟨hs,m,h⟩
    · exact Or.inl ⟨hs,Or.inl fun x hx => (hn x hx).trans (h x hx)⟩
    · exact Or.inl ⟨hs,Or.inr fun x hx => (hq x hx).trans (h x hx)⟩
    exact Or.inr ⟨hs,m,fun x hx => by rw [hn x hx,hq x hx,h x hx]⟩

theorem rep_key (z : u.lower) (i : F) : (u.rep z i).key = u.key := by
  refine ((u.rep z i).same u).mpr ⟨rfl,rfl,?_,?_,rfl⟩
  · change u.q + z.val - u.q ∈ u.lower
    rw [add_sub_cancel_left]; exact z.property
  change u.n + i • u.C = u.n ∨ u.n + i • u.C = u.n + u.C
  rcases scalar_cases i with rfl|rfl <;> simp

def liftRep (z : u.lower × F) : {v : Packet d // v.key = u.key} :=
  ⟨u.rep z.1 z.2,u.rep_key z.1 z.2⟩

theorem rep_bijective : Function.Bijective u.liftRep := by
  constructor
  · rintro ⟨z,i⟩ ⟨w,j⟩ he
    have hq : u.q + z.val = u.q + w.val := congrArg (fun x => x.val.q) he
    have hn : u.n + i • u.C = u.n + j • u.C := congrArg (fun x => x.val.n) he
    have hh := add_left_cancel hn
    refine Prod.ext (Subtype.ext (add_left_cancel hq)) ?_
    change i = j
    rcases scalar_cases i with rfl|rfl <;> rcases scalar_cases j with rfl|rfl <;>
      simp [u.nz,Ne.symm u.nz] at hh ⊢
  rintro ⟨v,hv⟩
  obtain ⟨hc,hJ,hq,hn,hp⟩ := (v.same u).mp hv
  obtain ⟨i,hi⟩ : ∃ i : F, u.n + i • u.C = v.n := by
    rcases hn with h|h
    · exact ⟨0,by rw [zero_smul,add_zero,h]⟩
    exact ⟨1,by rw [one_smul,h]⟩
  exact ⟨(⟨v.q-u.q,hq⟩,i),Subtype.ext (Packet.ext _ hc.symm hJ.symm
    (add_sub_cancel _ _) hp.symm (u.flag_eq hv).symm hi)⟩

theorem eight : Nat.card {v : Packet d // v.key = u.key} = 8 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ u.rep_bijective),Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := F) (V := u.lower),Nat.card_zmod,u.lower_rank]
  decide +kernel

end Gruppen2048.Binary.Fourth.Flat.Packet
