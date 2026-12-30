module
public import Gruppen2048.FlatVSpinOnto

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i : Index} {p : Triple i.N}

instance : DecidableEq (Six Bool) := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩
  exact decidable_of_iff (a = g ∧ b = h ∧ c = i ∧ d = j ∧ e = k ∧ f = l) (by simp)

def unpack6 (b : Form) : Six Bool :=
  ⟨b.val.testBit 0,b.val.testBit 2,b.val.testBit 5,b.val.testBit 1,b.val.testBit 3,b.val.testBit 4⟩

def pack6 (v : Six Bool) : Form :=
  ⟨(v.r.toNat + 2*v.d.toNat + 4*v.s.toNat + 8*v.e.toNat + 16*v.f.toNat + 32*v.t.toNat)%64,
    Nat.mod_lt _ (by decide)⟩

theorem six_left (u : Six Bool) : unpack6 (pack6 u) = u := by
  obtain ⟨a,b,c,d,e,f⟩ := u
  exact (by decide +kernel : ∀ a b c d e f, unpack6 (pack6 ⟨a,b,c,d,e,f⟩) = ⟨a,b,c,d,e,f⟩) a b c d e f

theorem six_right : ∀ u, pack6 (unpack6 u) = u := by decide +kernel

def plus6 (x y : Six Bool) : Six Bool :=
  ⟨x.r ^^ y.r,x.s ^^ y.s,x.t ^^ y.t,x.d ^^ y.d,x.e ^^ y.e,x.f ^^ y.f⟩

def change6 (b : Form) (u : Six Bool) : Form := pack6 (plus6 (unpack6 b) u)

def perturb (k : Six i.N) (u : Six Bool) : Six i.N :=
  ⟨last k.r u.r,last k.s u.s,last k.t u.t,last k.d u.d,last k.e u.e,last k.f u.f⟩

theorem last_twice (x : i.N) (a b : Bool) : last (last x a) b = last x (a ^^ b) := by
  have hw : i.W*i.W = 1 := by rw [Index.W,← map_mul,(L.v_prop _).2,map_one]
  cases a <;> cases b <;> simp [last,mul_assoc,hw]

theorem Site.data_last (v : Site) (a b : Form) :
    v.data a b = perturb (v.data a 0) (unpack6 b) := by
  have hh (k : v.i.N) (j : ℕ) := vary_last k a b j
  simp only [data,Six.varyAll,hh,perturb,unpack6]

theorem Site.data_change (v : Site) (a b : Form) (u : Six Bool) :
    v.data a (change6 b u) = perturb (v.data a b) u := by
  rw [v.data_last a (change6 b u),v.data_last a b,change6,six_left]
  simp only [plus6,perturb,last_twice]

namespace Bil
noncomputable def delta (q : Bil p.M) : Six Bool :=
  ⟨q.squareBit p.X p.r,q.squareBit p.Y p.s,q.squareBit p.Z p.t,
    q.crossBit p.X p.Y p.r p.s p.d,q.crossBit p.X p.Z p.r p.t p.e,q.crossBit p.Y p.Z p.s p.t p.f⟩

theorem twist {v : Site} {p t : Triple v.i.N} (q : Bil p.M) (h : Valid p)
    (hp : v.Matches p) (ht : v.Matches t) (hd : actual t = perturb (actual p) q.delta) :
    Nonempty (t.M ≃* q.Spin h.tip) := by
  have ha := congrArg Six.r hd
  have hb := congrArg Six.s hd
  have hc := congrArg Six.t hd
  have hu := congrArg Six.d hd
  have hv := congrArg Six.e hd
  have hw := congrArg Six.f hd
  apply q.spin_equiv h
  refine ⟨q.stamp h p.own.one h.r hp.1 (ht.1.trans hp.1.symm) ha,
    q.stamp h p.own.two h.s hp.2.1 (ht.2.1.trans hp.2.1.symm) hb,
    q.stamp h p.own.three h.t hp.2.2 (ht.2.2.trans hp.2.2.symm) hc,?_,?_,?_⟩
  · exact (congrArg (q.liftBase h h.tip) hu).trans (q.cross h p.own.a _ _)
  · exact (congrArg (q.liftBase h h.tip) hv).trans (q.cross h p.own.b _ _)
  exact (congrArg (q.liftBase h h.tip) hw).trans (q.cross h p.own.c _ _)

end Bil
end Gruppen2048.Flat.V
