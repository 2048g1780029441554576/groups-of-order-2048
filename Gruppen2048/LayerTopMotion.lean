module

public import Gruppen2048.LayerTransportTop

/-! Die freie oberste Schicht wirkt durch Translationen auf der
markierten Faser. Der lineare Anteil eines Rahmenwechsels ist der
Basiswechsel der quadratischen Formen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Layers Third.Layers.Model FactorModel

variable {d e h k : ℕ} {a : Frame d e h k}

def OnTop (a : Frame d e h k) (P : First d) (U : V k ≃* V k) : Prop :=
  ∃ (Q : First e) (Z : First h), a.1.Admits a.1 (P,Q,Z) ∧
    (∀ z, U (Multiplicative.ofAdd (a.2.T z)) = Multiplicative.ofAdd (a.2.T (Z z))) ∧
    (∀ x z, U (Multiplicative.ofAdd (a.2.C x z)) = Multiplicative.ofAdd (a.2.C (P x) (Z z)))

theorem OnTop.one (a : Frame d e h k) : OnTop a 1 (MulEquiv.refl _) :=
  ⟨1,1,Datum.Admits.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem onTop_exists (P : stab a) : ∃ U, OnTop a P.val U := by
  obtain ⟨Q,Z,U,hQ,hT,hC⟩ := (show Link a a P.val from P.property)
  exact ⟨U,Q,Z,hQ,hT,hC⟩

theorem OnTop.unique {P : First d} {U U' : V k ≃* V k} (h : OnTop a P U)
    (h' : OnTop a P U') : U = U' := by
  obtain ⟨Q,Z,m,hT,hC⟩ := h
  obtain ⟨Q',Z',m',hT',hC'⟩ := h'
  obtain ⟨rfl,rfl⟩ := lower_unique m m'
  exact upper_unique a.2 (fun z => (hT z).trans (hT' z).symm)
    (fun x z => (hC x z).trans (hC' x z).symm)

theorem top_induced {p q : Fourth.Label d e h k} (hp : base p = a) (hq : base q = a)
    {P : First d} {U : V k ≃* V k} {i : Parent p ≃* Parent q}
    {j : Fourth.Label.GroupOf p ≃* Fourth.Label.GroupOf q}
    (hi : ∀ x, (i x).val.1 = P x.val.1) (hj : Induces U i j) : OnTop a P U := by
  obtain ⟨Q,Z,m,hz⟩ := layer_maps (p := p) (q := q) i hi
  have he : (base p).1.Admits (base q).1 (P,Q,Z) ∧
      (∀ z, U (Multiplicative.ofAdd ((base p).2.T z)) =
        Multiplicative.ofAdd ((base q).2.T (Z z))) ∧
      (∀ x z, U (Multiplicative.ofAdd ((base p).2.C x z)) =
        Multiplicative.ofAdd ((base q).2.C (P x) (Z z))) :=
    ⟨m,map_last (p := p) (q := q) hi hz hj⟩
  rw [hp,hq] at he
  exact ⟨Q,Z,he⟩

def topLinear (P : First d) (U : V k ≃* V k) :
    (Pair d → Vec k) →ₗ[F] (Pair d → Vec k) where
  toFun := changeColumns P (lin U)
  map_add' := changeColumns_add _ _
  map_smul' := descend_smul _ (map_zero (changeColumnsEquiv P (lin U)))

theorem top_diag (P : First d) (U : V k ≃* V k) (l : Pair d → Vec k) (x : Vec d) :
    diag (topLinear P U l) (P x) = lin U (diag l x) := changeColumns_diag P (lin U) l x

theorem top_one (l : Pair d → Vec k) : topLinear 1 (MulEquiv.refl _) l = l :=
  changeColumns_refl l

theorem top_cochain (P : First d) (U : V k ≃* V k) (l : Pair d → Vec k) :
    ∃ b : Vec d → Vec k, ∀ x y, lin U (bil l x y) - bil (topLinear P U l) (P x) (P y)
      + b (x+y) = b x + b y := by
  let c (x y) := lin U (bil l x y) - bil (topLinear P U l) (P x) (P y)
  have he (x y z) : c x y + c (x+y) z = c y z + c x (y+z) := by
    simp only [c,bil,map_add,Pi.add_apply,add_mul,mul_add,add_smul,Finset.sum_add_distrib]
    abel
  obtain ⟨b,_,hb⟩ := split_diagonal c (by simp [c,bil]) (by simp [c,bil])
    he (fun x => sub_eq_zero.mpr (top_diag P U l x).symm)
  exact ⟨b,hb⟩

end Gruppen2048.Binary.Fourth.Layer
