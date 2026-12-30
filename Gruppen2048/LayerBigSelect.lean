module

public import Gruppen2048.LayerBigFront
public import Gruppen2048.LayerBigShape

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

open Third.Wide.Three

variable {r n e h k : ℕ} {M N : List PQ} {l t : Rays}
  {A : Datum (r+n) e h} {b : Next A k} {w v : Wire} {xs : List Mat}

def select (r n h k : ℕ) (v : Wire) (t : Rays) (N : List PQ) (xs : List Mat) :=
  let u := v.tag k (units (r+n)) (units h) t
  (N.all fun y => !(Nat.beq (v.tag k y.1 y.2 t) u) || decide (y.1.take r ∈ xs)) &&
    (xs.all fun a => N.any fun y =>
      decide (y.1.take r = a) && accepts (r+n) h k v y (y.1,units k))

theorem selected (scope : Scope r n A.s M)
    (hw : w.Fits A.S A.B) (hv : v.Fits b.T b.C)
    (hc : certifies (r+n) e h w l M N = true)
    (ht : select r n h k v t N xs = true) :
    Front (r := r) (n := n) (stab ⟨A,b⟩) xs := by
  have act := Root.active scope.moves hw hc
  simp only [certifies,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Nat.beq_eq,decide_eq_true_eq] at hc
  simp only [select,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ht
  intro P
  constructor
  · intro hp
    have hl : Link ⟨A,b⟩ ⟨A,b⟩ P := hp
    have hh : P ∈ Third.Wide.parent A.s := by
      obtain ⟨Q,_,_,hg,_,_⟩ := hl
      exact (middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩
    obtain ⟨x,hx,hp'⟩ := scope.covers P hh
    have hx' := scope.supp.link (a := ⟨A,b⟩) (b := ⟨A,b⟩) hp' hl
    have hm := scope.moves.valid _ hx
    have he : w.tag h x.1 x.2 l = w.tag h (units (r+n)) (units e) l := by
      obtain ⟨Q,Z,_,hg,_,_⟩ := hx'
      obtain rfl : Q = pick e x.2 := middle_match_unique _ _ _ _ _ hg.quad_eq hm.quad_eq
      exact ((tag_eq (a := low A) hw hm.p hm.q l).symm.trans (low_mark hg l).symm).trans
        (tag_eq (a := low A) hw (units_ok _) (units_ok _) l)
    have h1 := hc.2 x hx
    simp only [he,Nat.beq_refl,Bool.true_eq_false,false_or] at h1
    obtain ⟨y,hy,hxy⟩ := h1
    have h2 := act.valid _ hy
    obtain ⟨Q,hg⟩ := h2.admits
    rw [hxy] at hx'
    have h3 : v.tag k y.1 y.2 t = v.tag k (units (r+n)) (units h) t :=
      ((tag_eq (a := high ⟨A,b⟩) hv h2.p h2.z t).symm.trans
        (high_mark (b := b) (c := b) hg hx' t).symm).trans
        (tag_eq (a := high ⟨A,b⟩) hv (units_ok _) (units_ok _) t)
    have h4 := ht.1 y hy
    simp only [h3,Nat.beq_refl,Bool.true_eq_false,false_or] at h4
    refine ⟨x.1.take r,hxy.symm ▸ h4,fun z => ?_⟩
    rw [hp',scope.shape _ hx,block_apply]
  · rintro ⟨a,ha,hp⟩
    obtain ⟨y,hy,rfl,hy'⟩ := ht.2 a ha
    have hh := fixed_high hv (act.valid _ hy) hy'
    obtain ⟨x,hx,hxy⟩ := hc.1 y hy
    have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hxy).1).1
    apply Supported.link (a := ⟨A,b⟩) (b := ⟨A,b⟩) scope.supp _ hh
    intro z
    rw [hp,← eq,scope.shape _ hx,block_apply]

#print axioms selected

end Gruppen2048.Binary.Fourth.Layer.Big
