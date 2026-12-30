module

public import Gruppen2048.CentralPart
public import Gruppen2048.CyclicActionIso
public import Gruppen2048.CyclicActionExtract
public import Gruppen2048.AffineBase

/-!
Der nichtzentrale Fall ist genau das Problem der affinen Äquivalenz
eines quadratischen Polynoms zusammen mit einer Linearform. Der lineare
Teil eines affinen Wechsels wirkt auf die markierte Zentralisatorgruppe.
-/

@[expose] public section

namespace Gruppen2048.Binary

open MarkedModel

variable {d h : ℕ}

namespace AffineScalar

theorem scalar_B (q : Scalar d) : B q.val = polar q.val := by
  have hn : norm q.val = q.val := by funext x; simp [norm, q.property.1]
  rw [B, hn]

theorem scalar_B_add (q : Scalar d) :
    ∀ x y z, B q.val (x+y) z = B q.val x z + B q.val y z := by
  rw [scalar_B]
  exact q.property.2

theorem scalar_B_self (q : Scalar d) (x : Vec d) : polar q.val x x = 0 := by
  have hx : x+x = 0 := by funext i; exact twice (x i)
  rw [polar, hx, q.property.1, ← sub_add_eq_sub_sub, twice, sub_zero]

def Data.mark (p : Data d) : Marked d :=
  ⟨p.lam,p.nonzero,polar p.q.val,p.q.property.2,
    fun x y => by rw [← scalar_B, B_symm],scalar_B_self p.q⟩

noncomputable def Data.model (p : Data d) (hh : 2 ≤ h) :
    CyclicModel.Data (MarkedGroup p.mark hh) d h :=
  ⟨p.mark,p.q,p.eps,markedGen p.mark hh,markedProj p.mark hh,
    hasMarked_markedGroup p.mark hh,hh,rfl⟩

theorem preserve {q r : Scalar d} {e u : F} (g : BasisChange d) (v : Vec d)
    (h : ∀ x, q.val x + e = r.val (g x + v) + u) :
    ∀ x y, polar q.val x y = polar r.val (g x) (g y) := by
  intro x y
  have he : (fun x => q.val x + e) = (fun x => r.val (g x + v) + u) := funext h
  rw [← scalar_B, ← scalar_B, ← B_const q.val e, he, B_const (fun x => r.val (g x + v))]
  exact B_affine (scalar_B_add r) g.toLinearMap v x y

end AffineScalar

namespace CyclicModel.Data

private theorem as_sum (x y : Multiplicative (Vec d)) : (x*y).toAdd = x.toAdd + y.toAdd := rfl

variable {D E : Type} [Group D] [Group E] (r : Data D d h) (s : Data E d h)

def affine : AffineScalar.Data d := ⟨r.p.l,r.p.ne,r.q,r.eps⟩

theorem related_iff [Finite E] :
    Nonempty (r.Carrier ≃* s.Carrier) ↔ AffineScalar.Related r.affine s.affine := by
  rw [r.equiv_iff s]
  constructor
  · rintro ⟨i,v,_,hf⟩
    obtain ⟨g,hg,hl,_⟩ := MarkedInvariant.exists_basisChange_of_mulEquiv
      (e := i) r.hh r.marked s.marked
      (by rw [r.marked.ker_eq_series, s.marked.ker_eq_series, series_iso])
    refine ⟨g,(s.π v).toAdd,hl,?_⟩
    intro x
    obtain ⟨a,ha⟩ := r.marked.onto (Multiplicative.ofAdd x)
    have h := hf a
    change r.q.val (r.π a).toAdd + r.eps = s.q.val (s.π (i a * v)).toAdd + s.eps at h
    rw [map_mul, as_sum, hg, ha] at h
    exact h
  · rintro ⟨g,v,hl,hf⟩
    have hb : ∀ x y, r.p.b x y = s.p.b (g x) (g y) := by
      rw [r.compatible, s.compatible]
      exact AffineScalar.preserve (q := r.q) (r := s.q) (e := r.eps) (u := s.eps) g v hf
    obtain ⟨i,_,hi⟩ := MarkedLift.exists_equiv_of_marked r.marked s.marked g hl hb
    obtain ⟨w,hw⟩ := s.marked.onto (Multiplicative.ofAdd v)
    refine ⟨i,w,r.map_z s i,?_⟩
    intro x
    change r.q.val (r.π x).toAdd + r.eps = s.q.val (s.π (i x * w)).toAdd + s.eps
    rw [map_mul, as_sum, hi, hw]
    exact hf _

end CyclicModel.Data

theorem other_part_count (hs : d+1+h = 11) (hh : 2 ≤ h) :
    Nat.card (OtherPart (d+1) h) = Nat.card (AffineScalar.Types d) := by
  have hs' : d+h+1 = 11 := by omega
  apply count_models (AffineScalar.relation d)
    (fun t => profile t = cyclicShape (d+1) h ∧ ¬centralFirst t)
    (fun p => (p.model hh).Carrier)
  · intro p
    rw [(p.model hh).card_power, hs']
    decide
  · intro p a e
    let r := p.model hh
    exact ⟨(cyclic_profile_iff a hs (by omega)).mpr
      (transfer_cyclic e.symm r.series_cyclic r.series_order),fun hc => r.noncentral (central_map e hc)⟩
  · rintro a ⟨hp,hn⟩
    obtain ⟨hc,ho⟩ := (cyclic_profile_iff a hs (by omega)).mp hp
    obtain ⟨r,⟨e⟩⟩ := CyclicModel.exists_data (d := d) hh
      (by rw [hs']; exact order_law a) hc ho hn
    obtain ⟨f⟩ := (r.related_iff (r.affine.model hh)).mpr ((AffineScalar.relation d).refl r.affine)
    exact ⟨r.affine,⟨e.symm.trans f⟩⟩
  · exact fun p q => (p.model hh).related_iff (q.model hh)

theorem cyclic_formula (hs : d+1+h = 11) (hh : 2 ≤ h) :
    profileCount (cyclicShape (d+1) h) = d+1 + Nat.card (AffineScalar.Types d) := by
  rw [cyclic_count hs hh, other_part_count hs hh]

end Gruppen2048.Binary
