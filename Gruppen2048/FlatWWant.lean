module
public import Gruppen2048.FlatWCarry

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
inductive Wish where
  | frame (b z h : ℕ)
  | shear (m : Matrix)
  | lift (x y z : ℕ)

def Wish.test (r : ProofRow) : Wish → Prop
  | .frame b z h => r.B = b ∧ r.Z = z ∧ (h = 0 ∨ r.H = h)
  | .shear m => r.B = 1 ∧ r.Z = 32 ∧ r.H = 128 ∧
    Matrix.mk r.cols.x r.cols.y r.cols.z = m
  | .lift x y z => r.B = 1 ∧ r.Z = 32 ∧ r.H = 128 ∧ r.x = x ∧ r.y = y ∧ r.z = z

instance (r : ProofRow) (w : Wish) : Decidable (w.test r) := by
  cases w <;> unfold Wish.test <;> infer_instance

variable {K : Type} {f : Param → K} {u v : Param}

def Can (f : Param → K) (u : Param) (w : Wish) :=
  ∃ (v : Param) (e : GroupOf v ≃* GroupOf u) (r : ProofRow), Acts r e ∧ f v = f u ∧ w.test r

def outerNum (l m n : Bool) := 256*l.toNat + 512*m.toNat + 1024*n.toNat + 32

def Checklist (s : Site) (R : ℕ → Wish → Prop) :=
  (R 0 (.frame 129 32 128) ∧ R 1 (.frame 9 32 128) ∧ R 2 (.frame 3 32 128) ∧
    R 3 (.frame 17 32 128) ∧ R 4 (.frame 5 32 128)) ∧
  (R 5 (.frame 1 33 0) ∧ R 6 (.frame 1 40 0) ∧ R 7 (.frame 1 96 0) ∧
    R 8 (.frame 1 160 0) ∧ R 9 (.frame 1 32 132)) ∧
  (∀ l m n : Bool, (l || m || n) = true → allowed s l m n →
    R (9+l.toNat+2*m.toNat+4*n.toNat) (.frame 1 (outerNum l m n) 0)) ∧
  (s.x.val = 0 → R 17 (.shear Matrix.unit.xy) ∧ R 19 (.shear Matrix.unit.xz)) ∧
  (s.y.val = 0 → R 18 (.shear Matrix.unit.yx) ∧ R 20 (.shear Matrix.unit.yz)) ∧
  (s.i.rho = false → R 21 (.lift 384 512 1024) ∧ R 22 (.lift 256 640 1024) ∧
    R 23 (.lift 256 512 1152))

instance (s : Site) (R : ℕ → Wish → Prop) [∀ j w, Decidable (R j w)] :
    Decidable (Checklist s R) := by unfold Checklist;infer_instance

theorem Checklist.map {s : Site} {R D : ℕ → Wish → Prop}
    (h : Checklist s R) (k : ∀ j w, R j w → D j w) : Checklist s D := by
  obtain ⟨⟨a,b,c,d,e⟩,⟨g,i,l,m,n⟩,r,x,y,z⟩ := h
  exact ⟨⟨k _ _ a,k _ _ b,k _ _ c,k _ _ d,k _ _ e⟩,
    ⟨k _ _ g,k _ _ i,k _ _ l,k _ _ m,k _ _ n⟩,
    fun a b c u v => k _ _ (r a b c u v),
    fun u => ⟨k _ _ (x u).1,k _ _ (x u).2⟩,fun u => ⟨k _ _ (y u).1,k _ _ (y u).2⟩,
    fun u => ⟨k _ _ (z u).1,k _ _ (z u).2.1,k _ _ (z u).2.2⟩⟩

theorem Can.frame {b z h : ℕ} (a : Can f u (.frame b z h)) (hn : h ≠ 0) :
    Seen f (f u) (decoded (triple u) b) (decoded (triple u) z) (decoded (triple u) h) := by
  obtain ⟨v,e,r,⟨eb,ez,eh,_⟩,hv,hc⟩ := a
  obtain ⟨hb,hz,hh⟩ := hc
  exact ⟨v,⟨e,by rwa [← hb],by rwa [← hz],by rwa [← hh.resolve_left hn]⟩,hv⟩

theorem Can.any {b z : ℕ} (a : Can f u (.frame b z 0)) :
    AnyH f (f u) (decoded (triple u) b) (decoded (triple u) z) := by
  obtain ⟨v,e,r,⟨eb,ez,eh,_⟩,hv,hc⟩ := a
  obtain ⟨hb,hz,_⟩ := hc
  exact ⟨_,v,⟨e,by rwa [← hb],by rwa [← hz],eh⟩,hv⟩

theorem Can.shear {m : Matrix} (a : Can f u (.shear m)) : AxisMove f u m := by
  obtain ⟨v,e,r,⟨eb,ez,eh,hr⟩,hv,hc⟩ := a
  obtain ⟨hb,hz,hh,hm⟩ := hc
  obtain ⟨hx,hy,hw⟩ := hr (by unfold ProofRow.cols;rw [hz];rfl)
  rw [hb] at eb
  rw [hz] at ez
  rw [hh] at eh
  refine ⟨v,e,⟨eb,ez,eh⟩,?_,hv⟩
  rw [matrix,hx,hy,hw,vec_proj,vec_proj,vec_proj]
  exact hm

end Steps
end Gruppen2048.Flat.V
