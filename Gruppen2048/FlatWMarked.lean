module
public import Gruppen2048.FlatWTwist

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
variable {i j : Index} {p : Triple i.N} {t : Triple j.N} {r : ProofRow}

def Acts (r : ProofRow) (e : p.M ≃* t.M) :=
  e (p.inc i.b) = decoded t r.B ∧ e (p.inc i.Z) = decoded t r.Z ∧
  e (p.inc i.H) = decoded t r.H ∧ (r.cols.start = Bits.O →
    e p.X = decoded t r.x ∧ e p.Y = decoded t r.y ∧ e p.Z = decoded t r.z)

theorem marked_cols {e : p.M ≃* t.M} (h : marked r e) : Columns.read e = r.cols := by
  obtain ⟨_,hz,_,hx,hy,hw⟩ := h
  simp only [Columns.read,hz,hx,hy,hw,vec_proj]
  rfl

theorem marked_start {u v : Param} (h : r.check u v) :
    ∃ e : (triple u).M ≃* (triple v).M, marked r e := by
  rw [← raw_eq,← raw_eq]
  have hl := (inspect_iff (raw_good v) _ _ _ _).mp h
  have he : Nat.card (raw u).M = Nat.card (raw v).M := by rw [Triple.card,Triple.card,Index.size,Index.size]
  let e : (raw u).M ≃* (raw v).M := MulEquiv.ofBijective hl.fit.hom
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hl.inj (raw_good u),he⟩)
  have he' (x) : e x = hl.fit.hom x := rfl
  refine ⟨e,?_,?_,?_,hl.fit.xval,hl.fit.yval,hl.fit.zval⟩
  · rw [he',hl.fit.base];exact congrArg Images.B hl.laws.hom_view
  · rw [he',hl.fit.base];exact congrArg Images.Z hl.laws.hom_view
  rw [he',hl.fit.base];exact congrArg Images.H hl.laws.hom_view

theorem half_off (i : Index) :
    Index.half i.b = false ∧ Index.half i.Z = false ∧ Index.half i.H = false := by
  obtain ⟨l,r,c⟩ := i
  exact (by decide +kernel : ∀ l r c, let i : Index := ⟨l,r,c⟩
    Index.half i.b = false ∧ Index.half i.Z = false ∧ Index.half i.H = false) l r c

theorem pull_move {e : p.M ≃* t.M} (b : Six Bool) (h : Valid p) (x : p.M) (s : Step i.N)
    (hz : (Columns.read e).start = Bits.O) :
    (((Bits.bil t b).pull e).move h x s).val = x := by
  change Bits.proj t (e (p.inc i.Z)) = Bits.O at hz
  have hh : ((Bits.bil t b).pull e).correction x s = false := by
    simp only [Bil.correction,Bil.liftBit,Bil.zz,Bil.pull,Bits.bil,hz,Bits.zero_l,Bits.zero_r,
      Bool.and_false,Bool.xor_false]
  rw [Bil.move,hh]
  rfl

end Steps
end Gruppen2048.Flat.V
