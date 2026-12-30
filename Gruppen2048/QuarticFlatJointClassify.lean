module

public import Gruppen2048.QuarticFlatJointMarks

/-! Every adapted frame and transverse value determines a unique bundle over the given stratum. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

variable {X : Floor d r} {v : Vec d}

noncomputable def transverse (b : Bundle d r k) (v : Vec d) : Covec k :=
  (rowEvalForm v).comp b.M

theorem Adapted.presents (h : Adapted p X U) (hv : a.C v = 1) (l : Covec k) :
    ∃ b : Bundle d r k, Presents p b U ∧ transverse b v = l := by
  obtain ⟨M,hl,hm,hs⟩ := h.derive v hv l
  obtain ⟨q,hq,hn⟩ := h.refinement hs
  let Q := rowsOf a (right U)
  have he (x) : read Q x = (U (quad a.S x)).2 := read_of a _ x
  have ht : partialLaw a.C (expand (markArray M Q)) := by
    refine (law_fits a (bit p.q) p.n ?_ ?_).mpr p.fits
    · intro x y hx hy
      rw [mark_eval,he,hm _ hy _ (p.axis x hx)]
    intro x hx
    rw [mark_eval,he,hs _ (p.axis x hx)]
  have hb : X.val ≤ LinearMap.range (Pairing.pureLinear a.C) := by
    rw [h.lower]; exact p.lower_le
  let b : Bundle d r k := ⟨a.C,a.nz,X,hb,Q,h.free,M,ht,q,hn⟩
  exact ⟨b,⟨rfl,fun x => Prod.ext (h.rows x) (he x).symm,hq,hm⟩,LinearMap.ext hl⟩

theorem Bundle.ext {c : Bundle d r k} (hC : b.C = c.C) (hX : b.X = c.X)
    (hQ : b.Q = c.Q) (hM : b.M = c.M) (hq : b.q = c.q) : b = c := by
  cases b; cases c
  simp only at *
  subst_vars
  rfl

theorem Presents.identical {c : Bundle d r k} (h : Presents p b U) (h' : Presents p c U)
    (hv : a.C v = 1) (hl : transverse b v = transverse c v) : b = c := by
  have he (z) := h.adapted.rad z
  apply Bundle.ext (h.char.symm.trans h'.char) (Subtype.ext (h.lower.trans h'.lower.symm))
  · exact read_ext fun x => (congrArg Prod.snd (h.rows x)).symm.trans (congrArg Prod.snd (h'.rows x))
  · apply LinearMap.ext
    intro z
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      have hh := h.mark (x + a.C x • v) (by
        rw [map_add,map_smul,hv,smul_eq_mul,mul_one,tensor_add_self]) _ (he z)
      have hh' := h'.mark (x + a.C x • v) (by
        rw [map_add,map_smul,hv,smul_eq_mul,mul_one,tensor_add_self]) _ (he z)
      have hv' : (b.M z).1 v = (c.M z).1 v := LinearMap.congr_fun hl z
      have ht := hh.symm.trans hh'
      simp only [rad_eq,map_add,map_smul,hv'] at ht
      exact add_right_cancel ht
    have hh := (h.bit_eq (he z)).symm.trans (h'.bit_eq (he z))
    rwa [rad_eq] at hh
  apply Scalar.ext
  intro z
  have hh := (h.square (topIn U z)).symm.trans (h'.square (topIn U z))
  simpa only [top_eq,map_zero,Prod.snd_zero,add_zero] using hh

set_option Elab.async false in
#print axioms Adapted.presents

end Gruppen2048.Binary.Fourth.Flat.Joint
