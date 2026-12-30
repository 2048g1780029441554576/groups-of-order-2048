module

public import Gruppen2048.CubicPlaneKeys

/-! Jeder Fixpunkt jenseits von Rang eins stammt bei mittlerer Schicht
der Dimension zwei aus einer der beiden geordneten Familien.
Sein Gewicht hängt nur von der Trägerebene und dem Operator ab. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Intrinsic Pairing

variable {d : ℕ} {P : First d}

theorem normalize (l a : Covec d) (ha : a ≠ 0) (hn : a ≠ l) :
    ∃ u : Line d, u.l = l ∧ u.tensor = lineTensor l a := by
  have hh : tensorSpan (lineTensor l a) ≠ ⊥ := by
    intro he
    have hr := lineTensor_rank l a ha hn
    rw [tensor_rows_finrank _ (lineTensor_inside _ _),he,finrank_bot] at hr
    contradiction
  obtain ⟨u,hu⟩ := LineKey.of_line (P := 1) hh (by rw [lineTensor_move]; rfl)
  exact ⟨u,((lineTensor_eq _ _ _ _ ha hn).mp hu.symm).1.symm,hu⟩

theorem cover (x : High P) :
    (∃ a : Pure P, a.key = x) ∨ ∃ b : Mixed P, b.key = x := by
  rcases plane_complete _ x.val.law x.val.quad (high_rank x) with
    ⟨l,g,a,b,hne,ha,hal,hb,hbg,he⟩ | ⟨l,g,b,hl,hg,hne,hb,he⟩
  · obtain ⟨u,hu,hua⟩ := normalize l a ha hal
    obtain ⟨v,hv,hvb⟩ := normalize g b hb hbg
    have h : mixedTensor u.l v.l u.b v.b = x.val.t :=
      (congrArg₂ (· + ·) hua hvb).trans he.symm
    exact Or.inr ⟨⟨u,v,by rwa [hu,hv],by rw [h,x.val.ht]⟩,high_ext h⟩
  · exact Or.inl ⟨⟨l,g,b,hl,hg,hne,hb,by rw [← he,x.val.ht]⟩,high_ext he.symm⟩

def planeRestrictions (P : First d) (L : Submodule F (Target d)) : Submodule F (Coeffs d) :=
  LinearMap.range ((changeCoeffs P 1 : Coeffs d →ₗ[F] Coeffs d) - LinearMap.id) ⊔
    Submodule.span F {a : Coeffs d | ∃ p ∈ L, ∃ m : Covec d,
       productCol p.1 m - p.2 • productCol m m = a}

noncomputable def mass (P : First d) (s : F) (l g : Covec d) : ℕ :=
  2 ^ Module.finrank F (planeRestrictions P
    (Submodule.span F ({(l,s),(g,s)} : Set (Target d)))).dualAnnihilator

theorem high_value (x : High P) (s : F) (l g : Covec d)
    (hs : tensorSpan x.val.t = Submodule.span F ({(l,s),(g,s)} : Set (Target d)))
    (hle : tensorRows x.val.t ≤ supportRows x.val.t) :
    x.val.value = mass P s l g := by
  have hg : x.val.gap = 0 := by rw [TensorKey.gap,high_rank,Nat.sub_self]
  have hr : restrictions P x.val.t = planeRestrictions P (tensorSpan x.val.t) := by
    rw [restrictions,sup_comm (tensorRows x.val.t),sup_assoc,sup_eq_right.mpr hle]
    rfl
  rw [TensorKey.value,ite_eq_left hg,TensorKey.Y,allowed_eq,hr,hs]
  rfl

theorem Pure.value (a : Pure P) : a.key.val.value = mass P 0 a.l a.g :=
  high_value a.key _ _ _ (pureTensor_span _ _ _ a.hl a.hg a.ne a.hb)
     (pureTensor_rows_le _ _ _ a.hl a.hg a.ne a.hb)

theorem Mixed.value (a : Mixed P) : a.key.val.value = mass P 1 a.u.l a.v.l :=
  high_value a.key _ _ _ (mixedTensor_span _ _ _ _ a.ne a.u.nz a.u.ne a.v.nz a.v.ne)
    (mixedTensor_rows_le _ _ _ _ a.ne a.u.nz a.u.ne a.v.nz a.v.ne)

end Gruppen2048.Binary.Third.Plane
