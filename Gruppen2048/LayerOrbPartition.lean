module

public import Gruppen2048.LayerWeights

/-! Eine Gewichtsformel für alle Klassenfunktionen liefert eine echte
Partition mit den angegebenen Repräsentanten. Dies gilt auch, wenn eine
Konjugationsklasse von mehreren Zeilen vertreten wird. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third

variable {G : Type} [Group G] {I : Type} [Fintype I]

def Invariant (H : Subgroup G) (f : G → ℕ) :=
  ∀ x y t : G, t ∈ H → x * t = t * y → f x = f y

noncomputable def total (H : Subgroup G) [Finite H] (f : G → ℕ) : ℕ :=
  let := Fintype.ofFinite H
  ∑ x : H, f x.val

def Formula {H : Subgroup G} [Finite H] (p : I → H) (w : I → ℕ) :=
  ∀ f : G → ℕ, Invariant H f → total H f = ∑ i, w i * f (p i).val

variable {H : Subgroup G} [Finite H] {p : I → H} {w : I → ℕ}

private theorem fibres {X : Type} [Fintype X] {C : Type} [DecidableEq C] (v : X → C) (c : C) :
    Fintype.card {x // v x = c} = ∑ x, if v x = c then 1 else 0 := by
  simp [Fintype.card_subtype,Finset.sum_boole]

open scoped Classical in
private theorem counts (h : Formula p w) (c : ConjClasses H) [Fintype H] :
    Fintype.card {x : H // ConjClasses.mk x = c} =
      Fintype.card {z : Σ i, Fin (w i) // ConjClasses.mk (p z.1) = c} := by
  classical
  let f (x : G) := if hx : x ∈ H then
    (if ConjClasses.mk (⟨x,hx⟩ : H) = c then 1 else 0 : ℕ) else 0
  have inv : Invariant H f := by
    intro x y t ht he
    have iff : x ∈ H ↔ y ∈ H := by
      constructor
      · intro hx
        rw [← show t⁻¹*(x*t) = y by rw [he,inv_mul_cancel_left]]
        exact H.mul_mem (H.inv_mem ht) (H.mul_mem hx ht)
      · intro hy
        rw [← show (t*y)*t⁻¹ = x by rw [← he,mul_inv_cancel_right]]
        exact H.mul_mem (H.mul_mem ht hy) (H.inv_mem ht)
    by_cases hx : x ∈ H
    · have hy := iff.mp hx
      have hh : ConjClasses.mk (⟨y,hy⟩ : H) = ConjClasses.mk (⟨x,hx⟩ : H) := by
        apply ConjClasses.mk_eq_mk_iff_isConj.mpr
        exact isConj_iff.mpr ⟨⟨t,ht⟩,mul_inv_eq_iff_eq_mul.mpr (Subtype.ext he.symm)⟩
      simp only [f,dite_eq_left hx,dite_eq_left hy,hh]
    · simp [f,hx,mt iff.mpr hx]
  have hf (x : H) : f x.val = if ConjClasses.mk x = c then 1 else 0 := by
    simp [f,x.property]
  have he : (∑ x : H, f x.val) = ∑ i, w i * f (p i).val := by
    convert h f inv using 1
    unfold total
    rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]
  rw [fibres (fun x : H => ConjClasses.mk x) c,
    fibres (fun z : Σ i, Fin (w i) => ConjClasses.mk (p z.1)) c,Fintype.sum_sigma]
  simp only [hf] at he
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * _ = ∑ _x : Fin (w i), if ConjClasses.mk (p i) = c then 1 else 0
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem partition (h : Formula p w) :
    ∃ part : H → I, (∀ i, Nat.card {x // part x = i} = w i) ∧
      ∀ x, ∃ t : H, x * t = t * p (part x) := by
  classical
  let := Fintype.ofFinite H
  let m := fun z : Σ i, Fin (w i) => ConjClasses.mk (p z.1)
  let e (c : ConjClasses H) : {x : H // ConjClasses.mk x = c} ≃ {z // m z = c} :=
    Fintype.equivOfCardEq (counts h c)
  let E := Equiv.ofFiberEquiv (f := ConjClasses.mk) (g := m) e
  refine ⟨fun x => (E x).1,fun i => ?_,fun x => ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquiv E (q := fun z => z.1 = i) (fun _ => Iff.rfl))]
    have hh := fibres (fun z : Σ i, Fin (w i) => z.1) i
    rw [Nat.card_eq_fintype_card,hh,Fintype.sum_sigma]
    change (∑ j : I, ∑ _x : Fin (w j), if j = i then 1 else 0) = w i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  · have hh : ConjClasses.mk (p (E x).1) = ConjClasses.mk x :=
      Equiv.ofFiberEquiv_map (f := ConjClasses.mk) (g := m) e x
    obtain ⟨t,ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hh)
    exact ⟨t,(mul_inv_eq_iff_eq_mul.mp ht).symm⟩

noncomputable def grouping {d e h k : ℕ} {a : Frame d e h k} {u : Eval.Block}
    (p : Fin u.entries.length → stab a)
    (hf : Formula p (fun i => (u.entries.get i).weight)) : Grouping a u :=
  ⟨p,(partition hf).choose,(partition hf).choose_spec.1,(partition hf).choose_spec.2⟩

#print axioms grouping

end Gruppen2048.Binary.Fourth.Layer.Orb
