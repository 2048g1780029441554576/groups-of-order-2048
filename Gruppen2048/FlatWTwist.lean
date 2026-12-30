module
public import Gruppen2048.FlatWGenerate

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
open L
variable {i : Index} {p t : Triple i.N}

theorem twist_map (q : Bil p.M) (h : Valid p)
    (c : t.Fits (q.liftBase h h.tip) (q.move h p.X p.r) (q.move h p.Y p.s) (q.move h p.Z p.t)) :
    ∃ e : t.M ≃* q.Spin h.tip,
      (∀ a, e (t.inc a) = q.liftBase h h.tip a) ∧ e t.X = q.move h p.X p.r ∧
        e t.Y = q.move h p.Y p.s ∧ e t.Z = q.move h p.Z p.t := by
  have hs : Function.Surjective c.hom := by
    intro x
    apply q.spin_all h c.hom.range _ _ _ _ x
    · exact fun a => ⟨_,c.base a⟩
    · exact ⟨_,c.xval⟩
    · exact ⟨_,c.yval⟩
    exact ⟨_,c.zval⟩
  let e : q.Spin h.tip ≃ p.M := ⟨Bil.Spin.val,Bil.Spin.mk,fun _ => rfl,fun _ => rfl⟩
  letI : Finite (q.Spin h.tip) := Finite.of_equiv _ e.symm
  have he : Nat.card t.M = Nat.card (q.Spin h.tip) := by rw [Nat.card_congr e,t.card,p.card]
  exact ⟨MulEquiv.ofBijective c.hom ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,he⟩),
    c.base,c.xval,c.yval,c.zval⟩

theorem twist_point (s : Point) (a b : Form) (q : Bil (s.model a).M) (h : Valid (s.model a))
    (he : b = change6 a q.delta) :
    ∃ e : (s.model b).M ≃* q.Spin h.tip,
      (∀ k, e ((s.model b).inc k) = q.liftBase h h.tip k) ∧
      e (s.model b).X = q.move h (s.model a).X (s.model a).r ∧
      e (s.model b).Y = q.move h (s.model a).Y (s.model a).s ∧
      e (s.model b).Z = q.move h (s.model a).Z (s.model a).t := by
  have hd : actual (s.model b) = perturb (actual (s.model a)) q.delta := by
    rw [s.fields,s.fields,he,s.s.data_change]
  have hp := s.fitsSite a
  have ht := s.fitsSite b
  let p := s.model a
  apply twist_map q h
  refine ⟨q.stamp h p.own.one h.r hp.1 (ht.1.trans hp.1.symm) (congrArg Six.r hd),
    q.stamp h p.own.two h.s hp.2.1 (ht.2.1.trans hp.2.1.symm) (congrArg Six.s hd),
    q.stamp h p.own.three h.t hp.2.2 (ht.2.2.trans hp.2.2.symm) (congrArg Six.t hd),?_,?_,?_⟩
  · exact (congrArg (q.liftBase h h.tip) (congrArg Six.d hd)).trans (q.cross h p.own.a _ _)
  · exact (congrArg (q.liftBase h h.tip) (congrArg Six.e hd)).trans (q.cross h p.own.b _ _)
  exact (congrArg (q.liftBase h h.tip) (congrArg Six.f hd)).trans (q.cross h p.own.c _ _)

def marked {j : Index} {t : Triple j.N} (r : ProofRow) (e : p.M ≃* t.M) :=
  e (p.inc i.b) = decoded t r.B ∧ e (p.inc i.Z) = decoded t r.Z ∧
  e (p.inc i.H) = decoded t r.H ∧ e p.X = decoded t r.x ∧
  e p.Y = decoded t r.y ∧ e p.Z = decoded t r.z

theorem normal (p : Triple i.N) (k : i.N) (l m n : Bool) :
    (⟨⟨⟨k,l⟩,m⟩,n⟩ : p.M) = p.inc k * (if l then p.X else 1) *
      (if m then p.Y else 1) * (if n then p.Z else 1) := by
  rw [← p.third.form,← p.second.form,← p.r.form,map_mul,map_mul,map_mul]
  simp only [apply_ite (⇑p.second.inc),apply_ite (⇑p.third.inc),map_one]
  rfl

theorem pure_code {b : Six Bool} {h : Valid p} (e : t.M ≃* (Bits.bil p b).Spin h.tip)
    (hk : ∀ a, e (t.inc a) = (Bits.bil p b).liftBase h h.tip a)
    (hx : e t.X = (Bits.bil p b).move h p.X p.r)
    (hy : e t.Y = (Bits.bil p b).move h p.Y p.s)
    (hz : e t.Z = (Bits.bil p b).move h p.Z p.t) (j : ℕ) :
    (e (decoded t j)).val = decoded p j := by
  have hk' (a) : (e (t.inc a)).val = p.inc a := by
    rw [hk,Bil.lift_val,Bil.liftBit,Bil.zz]
    simp only [Bits.bil,Bits.pr_base,Bits.zero_l,Bool.and_false,Tip.no]
  have hx' : (e t.X).val = p.X := by rw [hx,Bil.move,Bits.clear];rfl
  have hy' : (e t.Y).val = p.Y := by rw [hy,Bil.move,Bits.clear];rfl
  have hz' : (e t.Z).val = p.Z := by rw [hz,Bil.move,Bits.clear];rfl
  have pair (x y) : (Bits.bil p b).B x y = Bits.pair b (Bits.proj p x) (Bits.proj p y) := rfl
  rw [decoded,decoded,normal,normal]
  generalize j.testBit 8 = l
  generalize j.testBit 9 = m
  generalize j.testBit 10 = n
  cases l <;> cases m <;> cases n <;>
    simp only [Bool.false_eq_true,↓reduceIte,mul_one,map_mul,Bil.times,hk',hx',hy',hz',
      pair,Bits.pr_base,Bits.pr_x,Bits.pr_y,Bits.pr_z,Bits.pr_mul,Bits.zero_l,
      Bits.pair,Bits.add,Bits.O,Bits.X,Bits.Y,Bits.Z,Bool.false_and,Bool.and_false,
      Bool.false_xor,Bool.xor_false,Tip.no]

end Steps
end Gruppen2048.Flat.V
