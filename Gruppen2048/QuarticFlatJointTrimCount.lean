module

public import Gruppen2048.QuarticFlatJointTrim
public import Gruppen2048.QuarticFlatJointClassSum

/-! Each fixed canonical mark represents precisely two to the radical dimension extensions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

variable {w : Vec d}

abbrev Canonical (g : BasisChange d) (C : Covec d) (w : Vec d) (K : BasisChange k) :=
  {M : Marks d k // roll C w g K M = M}

noncomputable def canonical (hw : C w = 1) (hg : ∀ x, C (g x) = C x)
    (u : Labels g C K) : Canonical g C w K :=
  ⟨trim C w u.val,(roll_iff hw hg).mpr ⟨trim_clean hw _,trim_stable hg u.property w⟩⟩

def extendMark (C : Covec d) (M : Marks d k) (l : Covec k) := M + l.smulRight (C,0)

theorem extend_match (C : Covec d) (M : Marks d k) (l : Covec k) :
    Match 1 1 C M (extendMark C M l) := by
  constructor
  · intro z
    change (M z).2 + l z * 0 = _
    rw [mul_zero,add_zero]
  intro x hx z
  change (M z).1 x + l z * C x = _
  rw [hx,mul_zero,add_zero]

theorem canonical_fiber (hw : C w = 1) (hg : ∀ x, C (g x) = C x) (v : Canonical g C w K) :
    Nat.card {u : Labels g C K // canonical hw hg u = v} = 2^k := by
  let T := {u : Labels g C K // canonical hw hg u = v}
  let f (u : T) : Covec k := (rowEvalForm w).comp u.val.val
  have he (u : T) : Match 1 1 C u.val.val v.val := by
    have hh := trim_match C w u.val.val
    rwa [show trim C w u.val.val = v.val from congrArg Subtype.val u.property] at hh
  have hi : Function.Injective f := by
    intro u u' hu
    refine Subtype.ext (Subtype.ext (mark_ext hw ?_ ?_ (fun z => LinearMap.congr_fun hu z)))
    · exact fun z => ((he u).square z).symm.trans ((he u').square z)
    exact fun x hx z => ((he u).mark x hx z).symm.trans ((he u').mark x hx z)
  have hs : Function.Surjective f := by
    intro l
    obtain ⟨hv,hm⟩ := (roll_iff hw hg).mp v.property
    let M := extendMark C v.val l
    have h := extend_match C v.val l
    have ht : MarkMove g C M K := h.stable (fun _ => rfl) hg (fun _ => rfl) (fun _ => rfl) hm
    have hj : trim C w M = v.val := by
      have hh := trim_match C w M
      refine mark_ext hw (fun z => (hh.square z).trans (h.square z))
        (fun x hx z => (hh.mark x hx z).trans (h.mark x hx z)) ?_
      exact fun z => (trim_clean hw M z).trans (hv z).symm
    refine ⟨⟨⟨M,ht⟩,Subtype.ext hj⟩,LinearMap.ext fun z => ?_⟩
    change (v.val z).1 w + l z * C w = l z
    rw [hw,hv,mul_one,zero_add]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),
    Nat.card_congr (Code.coordinates k).toEquiv,Nat.card_eq_fintype_card,Third.Pairing.vec_card]

theorem labels_canonical (hw : C w = 1) (hg : ∀ x, C (g x) = C x) (X : Floor d r)
    (K : BasisChange k) :
    labels g C X K = 2^k * tally (fun v : Canonical g C w K => contribution g C X K v.val) := by
  rw [labels,tally_fiber (canonical hw hg),← mul_tally]
  apply tally_congr
  intro v
  rw [← canonical_fiber hw hg v,← tally_const]
  apply tally_congr
  intro u
  have he : trim C w u.val.val = v.val := congrArg Subtype.val u.property
  rw [← he]
  exact Related.equal ⟨trim_match C w u.val.val,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun q => by rw [advance_one]⟩

set_option Elab.async false in
#print axioms labels_canonical

end Gruppen2048.Binary.Fourth.Flat.Joint
