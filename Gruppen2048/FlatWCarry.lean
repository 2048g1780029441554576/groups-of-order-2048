module
public import Gruppen2048.FlatWMarked

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
variable {r : ProofRow} {p v : Point} {a : Form}

def out (p : Point) (a : Form) (r : ProofRow) (b : Form) :=
  change6 a (r.cols.pull p.s (unpack6 b))

theorem carry {e : (p.model a).M ≃* (v.model 0).M} (h : marked r e) (b : Form) :
    ∃ g : (p.model (out p a r b)).M ≃* (v.model b).M, Acts r g := by
  let q := Bits.bil (v.model 0) (unpack6 b)
  have he : out p a r b = change6 a (q.pull e).delta := by
    rw [out,← marked_cols h,← Columns.pull_eq]
  have hv : b = change6 0 q.delta := by
    unfold q
    rw [Bits.pure_delta,zero_plus]
  let hp := p.valid a
  let ht := v.valid 0
  obtain ⟨s,sk,sx,sy,sz⟩ := twist_point p a _ (q.pull e) hp he
  obtain ⟨t,tk,tx,ty,tz⟩ := twist_point v 0 b q ht hv
  let m := q.lift ht.tip hp.tip e (hp.tip_map ht e)
  let g := (s.trans m).trans t.symm
  have hit {x : (p.model (out p a r b)).M} {y : (p.model a).M} {n : ℕ}
      (hs : (s x).val = y) (hy : e y = decoded (v.model 0) n) :
      g x = decoded (v.model b) n := by
    apply t.symm_apply_eq.mpr
    apply Bil.Spin.ext
    rw [pure_code t tk tx ty tz]
    change e (s x).val = _
    rw [hs,hy]
  have base {k : p.s.i.N} (hk : Index.half k = false) :
      (s ((p.model (out p a r b)).inc k)).val = (p.model a).inc k := by
    rw [sk,Bil.lift_val,Bil.liftBit,hk,Bool.false_and,Tip.no]
  obtain ⟨c,d,l⟩ := half_off p.s.i
  obtain ⟨hb,hz,hh,hx,hy,hw⟩ := h
  refine ⟨g,hit (base c) hb,hit (base d) hz,hit (base l) hh,?_⟩
  intro ho
  have hu : (Columns.read e).start = Bits.O := by
    rw [marked_cols (show marked r e from ⟨hb,hz,hh,hx,hy,hw⟩),ho]
  refine ⟨hit ?_ hx,hit ?_ hy,hit ?_ hw⟩
  · rw [sx];exact pull_move _ _ _ _ hu
  · rw [sy];exact pull_move _ _ _ _ hu
  rw [sz];exact pull_move _ _ _ _ hu

theorem fast {k : ℕ} (h : Fast.check (p,a) v r k) (b : Form) :
    ∃ e : GroupOf (p,out p a r b) ≃* GroupOf (v,b), Acts r e := by
  obtain ⟨e,he⟩ := marked_start (Fast.certified h)
  exact carry (p:=p) (v:=v) (a:=a) (e:=e) he b

#print axioms fast
end Steps
end Gruppen2048.Flat.V
