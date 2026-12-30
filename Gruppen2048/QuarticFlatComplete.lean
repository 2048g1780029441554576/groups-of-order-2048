module

public import Gruppen2048.QuarticFlatCanonical
public import Gruppen2048.QuarticFlatRead

/-! Every flat label with a two-dimensional middle layer is represented by the point model. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart

open Third PC

variable {n : ℕ} {G : Type} [Group G] {a : Chart (n+1) G} {s : G}

theorem model [Finite G] (a : Chart (n+1) G) (hc : Nat.card G = 2^(n+5)) :
    ∃ (p : Point n) (b : Vec 2), p.Spans b ∧ Nonempty (p.GroupOf b ≃* G) := by
  obtain ⟨s,⟨l⟩⟩ := a.split_exists
  obtain ⟨q,f,hm⟩ := canonical l
  obtain ⟨t,ht⟩ := l.root
  refine ⟨l.point q,a.P (a.X s),l.spans q,(l.point q).extend_iso _ hc
    (f.pack q) (a.Z t 0 * s) (f.pack_mul q hm) ?_ ?_ (f.pack_inj q) ?_⟩
  · intro x
    have hu : a.C (a.X (f.pack q ((l.point q).auto (a.P (a.X s)) x))) = 0 := by
      rw [f.pack_top,l.ek]
    rw [← mul_assoc,a.pass hu,mul_assoc,f.pack_turn,MulAut.conj_apply,inv_mul_cancel_right,
      mul_assoc]
  · change a.Z 0 0 * (l.i (a.P (a.X s)) * f.u 0) = _
    rw [a.identity,f.zero,mul_one,one_mul,mul_assoc,← mul_assoc s,a.shift,l.outer,
      one_mul,zero_add,mul_assoc _ s s]
    rw [ht,← mul_assoc,a.add,← mul_assoc,a.add,tensor_add_self,zero_add,zero_add,tensor_add_self,a.identity,
      one_mul]
  · intro x h
    have he := congrArg (fun y => a.C (a.X y)) h
    rw [a.xm,a.xm,f.pack_top,a.zx,zero_add,map_add,l.ek,l.outer,zero_add,a.x1,map_zero] at he
    exact one_ne_zero he

end Chart

theorem complete {n : ℕ} (p : Rows (n+1) 2) :
    ∃ (a : Point n) (b : Vec 2), a.Spans b ∧ Nonempty (a.GroupOf b ≃* Label.GroupOf p.val) := by
  obtain ⟨r,hr,ht⟩ := p.property
  obtain ⟨a⟩ := Bottom.read p.val hr ht
  have hc : Nat.card (Label.GroupOf p.val) = 2^(n+5) := by
    rw [PC.shape_card (Label.shape p.val)]
    simp only [List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  have : Finite (Label.GroupOf p.val) := Nat.finite_of_card_ne_zero
    (by rw [hc]; exact pow_ne_zero _ (by decide +kernel))
  exact a.model hc

end Gruppen2048.Binary.Fourth.Flat
