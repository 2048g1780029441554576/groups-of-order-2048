module
public import Gruppen2048.FlatVConcrete

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

variable {i j : Index} {p : Triple i.N} {t : Triple j.N} {G : Type} [Group G]

def inside (t : Triple j.N) (a : t.M) : Prop :=
  a.flag = false ∧ a.low.flag = false ∧ a.low.low.flag = false ∧ Index.odd a.low.low.low = false
instance (a : t.M) : Decidable (inside t a) := by unfold inside;infer_instance

theorem Valid.inside_iff (h : Valid t) (a : t.M) : inside t a ↔ a ∈ series t.M 1 := by
  rw [h.first_eq]
  constructor
  · obtain ⟨⟨⟨k,l⟩,m⟩,n⟩ := a
    rintro ⟨hn,hm,hl,hk⟩
    change n = false at hn
    change m = false at hm
    change l = false at hl
    subst n m l
    exact ⟨k,hk,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨rfl,rfl,rfl,ha⟩

def independent (t : Triple j.N) (a x y z : t.M) :=
  ∀ s l m n : Bool, inside t ((if s then a else 1) * tailWord x y z l m n) →
    s = false ∧ l = false ∧ m = false ∧ n = false
instance (a x y z : t.M) : Decidable (independent t a x y z) := by unfold independent;infer_instance

def bodyTest (i : Index) (u : Images G) :=
  u.H*u.Z = u.Z*u.H ∧ u.H*u.H = (if i.eps then u.B^4 else 1) ∧
  u.H*u.B = (if i.rho then u.B^4 else 1)*u.B*u.H ∧
  u.B^8 = 1 ∧ u.T^4 = 1 ∧ u.T*u.B = u.B*u.B^(4*(tbl i.old).κ)*u.T ∧
  u.B^(4*(tbl i.old).κ)*u.T = u.T*u.B^(4*(tbl i.old).κ) ∧
  u.Z*u.B*u.Z⁻¹ = u.T^3*u.B ∧
  u.Z*u.T*u.Z⁻¹ = u.T^3*u.B^2*(u.T^2)^(tbl i.old).γ*(u.B^4)^(tbl i.old).η ∧
  u.Z^4 = Table.eval u.B u.T (tbl i.old).last

instance [DecidableEq G] (i : Index) (g : Images G) : Decidable (bodyTest i g) := by
  unfold bodyTest;infer_instance

theorem body_iff (i : Index) (g : Images G) : bodyTest i g ↔ g.Law i := by
  constructor
  · rintro ⟨v,s,t,w,r,b,c,d,e,f⟩;exact ⟨⟨w,r,b,c,d,e,f⟩,s,t,v⟩
  rintro ⟨⟨w,r,b,c,d,e,f⟩,s,t,v⟩;exact ⟨v,s,t,w,r,b,c,d,e,f⟩

instance [DecidableEq G] (g : Images G) (x : G) (s : Step i.N) : Decidable (Push g x s) := by
  unfold Push OnThree;infer_instance

def inspect (p : Triple i.N) (t : Triple j.N) (g : Images t.M) (x y z : t.M) : Prop :=
  bodyTest i g ∧ (g.read i.W ≠ 1 ∧ g.read i.H ≠ 1 ∧ g.read i.H ≠ g.read i.W) ∧
  independent t g.Z x y z ∧ Push g x p.r ∧ Push g y p.s ∧ Push g z p.t ∧
  g.read p.d = ⁅y,x⁆ ∧ g.read p.e = ⁅z,x⁆ ∧ g.read p.f = ⁅z,y⁆

instance (p : Triple i.N) (t : Triple j.N) (g : Images t.M) (x y z : t.M) :
    Decidable (inspect p t g x y z) := by
  letI : DecidableEq t.M := mEq
  letI : Decidable (bodyTest i g) := inferInstance
  letI : Decidable (Push g x p.r) := inferInstance
  unfold inspect
  infer_instance

theorem inspect_iff (ht : Valid t) (g : Images t.M) (x y z : t.M) :
    inspect p t g x y z ↔ Link p g x y z := by
  have he : independent t g.Z x y z ↔ Free g.Z x y z := by
    simp only [independent,Free,ht.inside_iff]
  rw [inspect,body_iff,he]
  constructor
  · rintro ⟨a,b,c,d,e,f,l,m,n⟩;exact ⟨a,b,c,d,e,f,l,m,n⟩
  rintro ⟨a,b,c,d,e,f,l,m,n⟩;exact ⟨a,b,c,d,e,f,l,m,n⟩
end Gruppen2048.Flat.V
