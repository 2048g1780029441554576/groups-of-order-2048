module

public import Gruppen2048.CubicWideProducts
public import Gruppen2048.CubicIntervalQuot
public import Gruppen2048.CubicPlanesId

/-! A tensor family has a unique smallest middle space. Enlarging this
space requires no further compatibility tests. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

variable {d e h r : ℕ}

abbrev Root (d r h : ℕ) := {a : Base d r h // a.rows = a.E}

abbrev Over (I : Submodule F (Coeffs d)) (e : ℕ) :=
  {E : Submodule F (Coeffs d) // I ≤ E ∧ Module.finrank F E = e}

abbrev Stratum (d e h r : ℕ) := {a : Base d e h // Module.finrank F a.rows = r}

def Base.resize (a : Base d e h) (E : Submodule F (Coeffs d))
    (hi : a.rows ≤ E) (hd : Module.finrank F E = r) : Base d r h where
  t := a.t
  E := E
  dim := hd
  inside f := (tensor_in_iff _ _).mpr ⟨a.quad f,(a.le_rows f).trans hi⟩
  law := a.law
  inj := a.inj

def rootOf (a : Stratum d e h r) : Root d r h :=
  ⟨a.val.resize a.val.rows le_rfl a.property,rfl⟩

def expand (a : Root d r h) (E : Over a.val.E e) : Base d e h :=
  a.val.resize E.val (a.property.le.trans E.property.1) E.property.2

theorem expand_rows (a : Root d r h) (E : Over a.val.E e) :
    (expand a E).rows = a.val.E := a.property

def splitRows (d e h r : ℕ) :
    Stratum d e h r ≃ Σ a : Root d r h, Over a.val.E e where
  toFun a := ⟨rootOf a,a.val.E,a.val.rows_le,a.val.dim⟩
  invFun x := ⟨expand x.1 x.2,by rw [expand_rows,x.1.val.dim]⟩
  left_inv a := Subtype.ext (Base.ext rfl rfl)
  right_inv := by
    rintro ⟨⟨⟨t,E,hd,hi,hl,hj⟩,he⟩,W⟩
    change (⨆ f, tensorRows (t f)) = E at he
    subst E
    rfl

theorem over_card (I : Submodule F (Coeffs d)) (hi : Module.finrank F I = r)
    (hr : r ≤ e) (he : e ≤ Module.finrank F (Coeffs d)) :
    Nat.card (Over I e) =
      frames (Module.finrank F (Coeffs d) - r) (e - r) / frames (e - r) (e - r) := by
  have heq : Module.finrank F (Coeffs d ⧸ I) + Module.finrank F I =
      Module.finrank F (Coeffs d) := Submodule.finrank_quotient_add_finrank I
  have eqv : Over I e ≃ Interval.Planes (LinearMap.id : (Coeffs d ⧸ I) →ₗ[F] (Coeffs d ⧸ I))
      (e - Module.finrank F I) := {
    toFun := fun E => ⟨E.val.map I.mkQ,Interval.stable_id _,
      Interval.finrank_map_eq I E.val E.property.1 E.property.2⟩
    invFun := fun W => ⟨W.val.comap I.mkQ,Interval.le_comap I W.val,
      Interval.finrank_comap_eq I W.val (hi.le.trans hr) W.property.2⟩
    left_inv := fun E => Subtype.ext (Interval.comap_map I E.val E.property.1)
    right_inv := fun W => Subtype.ext (Interval.map_comap I W.val) }
  rw [Nat.card_congr eqv,Interval.planes_id _ (by omega),hi,
    show Module.finrank F (Coeffs d ⧸ I) = Module.finrank F (Coeffs d) - r by omega]

theorem stratum_card (d e h r : ℕ) (hr : r ≤ e) (he : e ≤ Module.finrank F (Coeffs d)) :
    Nat.card (Stratum d e h r) = Nat.card (Root d r h) *
      (frames (Module.finrank F (Coeffs d) - r) (e - r) / frames (e - r) (e - r)) := by
  classical
  let : Fintype (Root d r h) := Fintype.ofFinite _
  rw [Nat.card_congr (splitRows d e h r),Nat.card_sigma]
  simp only [fun a : Root d r h => over_card a.val.E a.val.dim hr he,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card (α := Root d r h)]

theorem base_card (d e h : ℕ) (hh : 2 ≤ h) (he : e ≤ Module.finrank F (Coeffs d)) :
    Nat.card (Base d e h) = ∑ r ∈ Finset.Icc 2 e, Nat.card (Root d r h) *
      (frames (Module.finrank F (Coeffs d) - r) (e - r) / frames (e - r) (e - r)) := by
  classical
  let : Fintype (Base d e h) := Fintype.ofFinite _
  have mem (a : Base d e h) (_ : a ∈ Finset.univ) :
      Module.finrank F a.rows ∈ Finset.Icc 2 e :=
    Finset.mem_Icc.mpr ⟨a.rows_lower hh,(Submodule.finrank_mono a.rows_le).trans_eq a.dim⟩
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,Finset.card_eq_sum_card_fiberwise
    (f := fun a : Base d e h => Module.finrank F a.rows) mem]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← stratum_card d e h r (Finset.mem_Icc.mp hr).2 he,Nat.card_eq_fintype_card,
    Fintype.card_subtype]

#print axioms base_card

#print axioms splitRows
#print axioms stratum_card

end Gruppen2048.Binary.Third.Wide
