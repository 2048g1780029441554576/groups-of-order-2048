module

public import Gruppen2048.QuarticFlatJointLiftCount

/-! The exact multiplicity of each stratum in the family of marked bundles. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {a : Base d e} {p : Base.Many.Data a}
    {b : Bundle d r k} {U : Coordinates e r k}

instance finiteBundle : Finite (Bundle d r k) := by
  let := Module.finite_of_finite F (M := Covec d)
  let := Module.finite_of_finite F (M := Rows d k)
  let := Module.finite_of_finite F (M := Marks d k)
  apply Finite.of_injective (fun t : Bundle d r k => (t.C,(t.X.val : Set (Coeffs d)),t.Q,t.M,t.q))
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Bundle.ext h.1 (Subtype.ext (SetLike.coe_injective h.2.1))
    h.2.2.1 h.2.2.2.1 h.2.2.2.2

abbrev OverKey (p : Data a) (hr : 0 < r) (he : e = r + k) :=
  {b : Bundle d r k // b.key hr he = p.key}

theorem over_equiv {X : Floor d r} (h : Adapted p X U) (hr : 0 < r) (he : e = r + k) :
    Nonempty (OverKey p hr he ≃ Slices U × Covec k) := by
  obtain ⟨v,hv⟩ := exists_dual_eq_one a.C a.nz
  choose V hV using fun t : OverKey p hr he => Presents.of_key hr he t.property
  have hs (t) : left (V t) = left U := by
    have hx : t.val.X = X := Subtype.ext ((hV t).lower.trans h.lower.symm)
    apply middleMatch_ext a.S
    intro x
    change (V t _).1 = (U _).1
    rw [(hV t).rows,h.rows,hx]
  let f := fun t : OverKey p hr he => ((⟨V t,hs t⟩ : Slices U),transverse t.val v)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro s t hf
    have hu : V s = V t := congrArg (fun z => z.1.val) hf
    have ha := hV s
    rw [hu] at ha
    exact Subtype.ext (ha.identical (hV t) hv (congrArg Prod.snd hf))
  rintro ⟨W,l⟩
  obtain ⟨b,hb,hl⟩ := (h.slice W).presents hv l
  let t : OverKey p hr he := ⟨b,hb.key hr he⟩
  exact ⟨t,Prod.ext (Subtype.ext ((hV t).unique hb)) hl⟩

noncomputable def multiplicity (r k : ℕ) :=
  2 ^ (r*k) * Nat.card (BasisChange k) * 2 ^ k

theorem over_card (p : Data a) (hr : 0 < r) (he : e = r + k) :
    Nat.card (OverKey p hr he) = if p.rank = r then multiplicity r k else 0 := by
  split
  next h =>
    obtain ⟨X,U,hu⟩ := adapted_exists p h he
    obtain ⟨E⟩ := over_equiv hu hr he
    rw [Nat.card_congr E,Nat.card_prod,Nat.card_congr (slice_equiv U),Nat.card_prod,
      Module.natCard_eq_pow_finrank (K := F) (V := (Vec r →ₗ[F] Vec k)),
      Module.natCard_eq_pow_finrank (K := F) (V := Covec k),
      Nat.card_zmod,Module.finrank_linearMap,Subspace.dual_finrank_eq,
      Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
    rfl
  next h =>
    have hn (t : OverKey p hr he) : False := by
      obtain ⟨V,hV⟩ := Presents.of_key hr he t.property
      exact h hV.rank
    let : IsEmpty (OverKey p hr he) := ⟨hn⟩
    simp

set_option Elab.async false in
#print axioms over_card

end Gruppen2048.Binary.Fourth.Flat.Joint
