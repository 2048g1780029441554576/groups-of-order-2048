module
public import Gruppen2048.FlatVOrdered

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {l : I}

instance mEq {N : Type} [Group N] [DecidableEq N] {s : Step N} : DecidableEq s.M := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  exact decidable_of_iff (x = y ∧ a = b) (by simp)

abbrev Tag := Fin 8 × Fin 8 × Fin 4

def rawB (l : I) (j : Fin 8) : K l := elt (1 + (j.val%4)*2 + j.val/4*16)
def rawZ (l : I) (j : Fin 8) : K l := elt (32 + j.val%2 + j.val/2%2*64)
def rawH (l : I) (j : Fin 4) : K l := elt (j.val%2*4+j.val/2*16)

def face (i : Index) (t : Tag) : Images i.N :=
  ⟨⟨rawB i.old t.2.1,false⟩,⟨rawZ i.old t.1,decide (4 ≤ t.1.val)⟩,⟨rawH i.old t.2.2,true⟩⟩

theorem raw_b : ∀ l, ∀ k : K l, 3 ≤ dep k → ∃ j, k*w = rawB l j := by decide +kernel
theorem raw_h : ∀ l, ∀ k : K l, 4 ≤ dep k → ∃ j, k = rawH l j := by decide +kernel
theorem raw_z : ∀ l, ∀ k : K l, oddZ k = true → Index.neat k → ∀ e : Bool,
    ∃ j : Fin 8, k = rawZ l j ∧ e = decide (4 ≤ j.val) := by decide +kernel

theorem Normalized.tag {s : Step i.N} (h : Normalized s.α) (hs : Mild s) :
    ∃ t, view s.α = face i t := by
  obtain ⟨x,hx,he⟩ := h.wb
  obtain ⟨y,hy,hu⟩ := h.wh
  obtain ⟨b,hb⟩ := raw_b _ x hx
  obtain ⟨a,ha⟩ := raw_h _ y hy
  have hw : s.α i.b = i.step.inc (rawB i.old b) := by rw [← hb,map_mul,he,Index.b,inv_mul_cancel_right]
  have hh : s.α i.H = ⟨rawH i.old a,true⟩ := by
    rw [← ha,← i.step.form y true,if_pos rfl,hu]
    exact (inv_mul_cancel_right (s.α i.H) i.H).symm
  have ht : ∀ l, oddZ (z : K l) = true := by decide +kernel
  obtain ⟨c,hc,hd⟩ := raw_z i.old (s.α i.Z).low ((hs.odd i.Z).trans (ht _)) h.neat (s.α i.Z).flag
  have hz : s.α i.Z = (⟨rawZ i.old c,decide (4 ≤ c.val)⟩ : i.N) := by
    rw [← hc,← hd]
  exact ⟨(c,b,a),by rw [view,hw,hh,hz];rfl⟩

def imgNum (u : Images i.N) := num u.Z*65536 + num u.B*256 + num u.H

def after (u : Images i.N) (k : i.N) : Images i.N :=
  ⟨k*u.B*k⁻¹,k*u.Z*k⁻¹,k*u.H*k⁻¹⟩

def testShift (u : Images i.N) (k : i.N) : Prop :=
  Index.odd k = false → Index.neat (after u k).Z.low → imgNum u ≤ imgNum (after u k)

instance (u : Images i.N) (k : i.N) : Decidable (testShift u k) := by unfold testShift;infer_instance

theorem Least.test {a : i.N →* i.N} (h : Least a) (k : i.N) : testShift (view a) k :=
  h.small k

def validFace (i : Index) (u : Images i.N) : Prop :=
  u.H*u.Z = u.Z*u.H ∧ testShift u u.H ∧ testShift u (u.Z*u.Z) ∧ testShift u (u.Z*u.Z*u.H) ∧
  u.H*u.H = (if i.eps then u.B^4 else 1) ∧
  u.H*u.B = (if i.rho then u.B^4 else 1)*u.B*u.H ∧
  u.B^8 = 1 ∧ u.T^4 = 1 ∧ u.T*u.B = u.B*u.B^(4*(tbl i.old).κ)*u.T ∧
  u.B^(4*(tbl i.old).κ)*u.T = u.T*u.B^(4*(tbl i.old).κ) ∧
  u.Z*u.B*u.Z⁻¹ = u.T^3*u.B ∧
  u.Z*u.T*u.Z⁻¹ = u.T^3*u.B^2*(u.T^2)^(tbl i.old).γ*(u.B^4)^(tbl i.old).η ∧
  u.Z^4 = Table.eval u.B u.T (tbl i.old).last

instance (i : Index) (u : Images i.N) : Decidable (validFace i u) := by unfold validFace;infer_instance

theorem Least.valid {a : i.N →* i.N} (h : Least a) : validFace i (view a) := by
  obtain ⟨⟨w,r,b,c,d,e,f⟩,s,t,v⟩ := Images.view_law a
  exact ⟨v,h.test _,h.test _,h.test _,s,t,w,r,b,c,d,e,f⟩

theorem face_law {u : Images i.N} (h : validFace i u) : u.Law i := by
  obtain ⟨v,_,_,_,s,t,w,r,b,c,d,e,f⟩ := h
  exact ⟨⟨w,r,b,c,d,e,f⟩,s,t,v⟩

def tid (t : Tag) := 32*t.1.val + 4*t.2.1.val + t.2.2.val

def FaceCheck (i : Index) (mask : ℕ) :=
  ∀ t : Tag, validFace i (face i t) ↔ mask.testBit (tid t) = true

instance (i : Index) (m : ℕ) : Decidable (FaceCheck i m) := by unfold FaceCheck;infer_instance
end Gruppen2048.Flat.V
