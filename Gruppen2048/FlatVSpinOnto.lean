module
public import Gruppen2048.FlatVPush

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {p : Triple i.N}

namespace Bil
variable (q : Bil p.M) (h : Valid p)

theorem spin_all (D : Subgroup (q.Spin h.tip))
    (hk : ∀ a, q.liftBase h h.tip a ∈ D)
    (hx : q.move h p.X p.r ∈ D) (hy : q.move h p.Y p.s ∈ D) (hz : q.move h p.Z p.t ∈ D)
    (x : q.Spin h.tip) : x ∈ D := by
  let ok (a : p.M) := (⟨a⟩ : q.Spin h.tip) ∈ D
  have hw : ok h.tip.w := by
    have hu := hk i.W
    have hb : q.liftBit i.W = false := by
      rw [liftBit,show Index.half i.W = false from (Index.hi_zero _).2.1,Bool.false_and]
    rw [lift_base,hb] at hu
    exact hu
  have adj {a : p.M} (b : Bool) (ha : ok (h.tip.add a b)) : ok a := by
    cases b
    · exact ha
    have hu : (⟨a*h.tip.w⟩ : q.Spin h.tip)*⟨h.tip.w⟩ = ⟨a⟩ := by
      apply Spin.ext q h.tip
      change h.tip.add (a*h.tip.w*h.tip.w) (q.B _ h.tip.w) = a
      rw [q.nilR h.tip.mem,Tip.no,mul_assoc,h.tip.sq,mul_one]
    show (⟨a⟩ : q.Spin h.tip) ∈ D
    rw [← hu]
    exact D.mul_mem ha hw
  have mul {a b : p.M} (ha : ok a) (hb : ok b) : ok (a*b) :=
    adj (q.B a b) (D.mul_mem ha hb)
  have base (k : i.N) : ok (p.inc k) := adj (q.liftBit k) (hk k)
  have lift {a : p.M} {s : Step i.N} (ha : q.move h a s ∈ D) : ok a := by
    have hu : ok (tilt p a (q.correction a s)) := ha
    cases hc : q.correction a s with
    | false => rw [hc] at hu;exact hu
    | true =>
      rw [hc] at hu
      have hh := mul (base (pen i)) (show ok (p.inc (pen i)*a) from hu)
      rwa [← mul_assoc,h.pen_sq,one_mul] at hh
  have pick {a : p.M} (b : Bool) (ha : ok a) : ok (if b then a else 1) := by
    split
    · exact ha
    exact D.one_mem
  obtain ⟨k,l,m,n,he⟩ := p.all x.val
  change ok x.val
  rw [he]
  exact mul (mul (mul (base k) (pick l (lift hx))) (pick m (lift hy))) (pick n (lift hz))

theorem spin_equiv {t : Triple i.N}
    (c : t.Fits (q.liftBase h h.tip) (q.move h p.X p.r) (q.move h p.Y p.s) (q.move h p.Z p.t)) :
    Nonempty (t.M ≃* q.Spin h.tip) := by
  have hs : Function.Surjective c.hom := by
    intro x
    apply q.spin_all h c.hom.range _ _ _ _ x
    · exact fun a => ⟨_,c.base a⟩
    · exact ⟨_,c.xval⟩
    · exact ⟨_,c.yval⟩
    exact ⟨_,c.zval⟩
  let e : q.Spin h.tip ≃ p.M := ⟨Spin.val,Spin.mk,fun _ => rfl,fun _ => rfl⟩
  letI : Finite (q.Spin h.tip) := Finite.of_equiv _ e.symm
  have he : Nat.card t.M = Nat.card (q.Spin h.tip) := by rw [Nat.card_congr e,t.card,p.card]
  exact ⟨MulEquiv.ofBijective c.hom ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,he⟩)⟩

end Bil
end Gruppen2048.Flat.V
