module

public import Gruppen2048.CubicWitnessMain

/-! Trifft die Massensumme genau, so sind die Obergrenzen der
Stabilisatoren die wahren Ordnungen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Witness

open Pairing Wide Moment

theorem mass_le {G X I : Type} [Group G] [MulAction G X] [Finite G] [Finite X] [Fintype I]
    (w : X → ℕ) (hw : ∀ (g : G) x, w (g • x) = w x) (r : I → X) (c : I → ℕ)
    (hsep : ∀ i j (g : G), g • r i = r j → i = j)
    (hc : ∀ i, c i * Nat.card (MulAction.stabilizer G (r i)) ≤ Nat.card G) :
    ∑ i, c i * w (r i) ≤ ∑ᶠ x, w x := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype]
  let O : I → Finset X := fun i => Finset.univ.filter fun y => y ∈ MulAction.orbit G (r i)
  have hO (i : I) (y : X) : y ∈ O i ↔ ∃ g : G, g • r i = y := by
    simp only [O,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
  have hcard (i : I) : c i ≤ (O i).card := by
    have h1 : Nat.card (MulAction.orbit G (r i)) * Nat.card (MulAction.stabilizer G (r i)) =
        Nat.card G := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (r i))
    have h2 : Nat.card (MulAction.orbit G (r i)) = (O i).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [← h2]
    exact Nat.le_of_mul_le_mul_right ((hc i).trans_eq h1.symm) Nat.card_pos
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.biUnion O)))
  rw [Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun i _ => ?_
    have he : ∑ y ∈ O i, w y = (O i).card * w (r i) := by
      rw [Finset.sum_const_nat]
      intro y hy
      obtain ⟨g,rfl⟩ := (hO i y).mp hy
      exact hw g _
    rw [he]
    exact Nat.mul_le_mul_right _ (hcard i)
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun y hi hj => hij ?_
    obtain ⟨g,rfl⟩ := (hO i y).mp hi
    obtain ⟨k,hk⟩ := (hO j _).mp hj
    exact hsep i j (k⁻¹*g) (by rw [mul_smul,← hk,inv_smul_smul])

theorem mass_exact {G X I : Type} [Group G] [MulAction G X] [Finite G] [Finite X] [Fintype I]
    (w : X → ℕ) (hw : ∀ (g : G) x, w (g • x) = w x) (r : I → X) (c : I → ℕ)
    (hsep : ∀ i j (g : G), g • r i = r j → i = j)
    (hc : ∀ i, c i * Nat.card (MulAction.stabilizer G (r i)) ≤ Nat.card G)
    (hsum : ∑ᶠ x, w x ≤ ∑ i, c i * w (r i)) (i : I) (hi : w (r i) ≠ 0) :
    c i * Nat.card (MulAction.stabilizer G (r i)) = Nat.card G := by
  classical
  let D : I → ℕ := fun j => Nat.card (MulAction.orbit G (r j))
  have hD (j : I) : D j * Nat.card (MulAction.stabilizer G (r j)) = Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (r j))
  have hle (j : I) : c j ≤ D j :=
    Nat.le_of_mul_le_mul_right ((hc j).trans_eq (hD j).symm) Nat.card_pos
  have h1 := (mass_le w hw r D hsep fun j => (hD j).le).trans hsum
  by_contra hn
  have hlt : c i < D i := lt_of_le_of_ne (hle i) fun he => hn (by rw [he]; exact hD i)
  have h2 : ∑ j, c j * w (r j) < ∑ j, D j * w (r j) :=
    Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (hle j))
      ⟨i,Finset.mem_univ i,Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hi)⟩
  exact (h2.trans_le h1).false

variable {d e m : ℕ} {ps : Places}

/-- Die Stabilisatorordnungen aller Zeilen einer vollständigen Liste. -/
theorem rows_exact (hp : GoodPlaces d m ps) (hd : d ≤ 6) (L : List Row)
    (hL : L.all (checkRow d m e (tables d ps)) = true) (ha : ascending (L.map Row.sig) = true)
    (hsum : moment d e 2 + 2*moment d e 0 ≤ (L.map (Row.mass d)).sum + 3*moment d e 1)
    (hdiv : L.all (fun r => Nat.beq (framesCalc d d / r.stab * r.stab) (framesCalc d d) && Nat.ble 2 r.dim) = true)
    (r : Row) (hr : r ∈ L) :
    Nat.card {P : First d // movedSpace P (rowSpan hp r) = rowSpan hp r} = r.stab := by
  classical
  have hrow (i : Fin L.length) := checkRow_sound hp hd (List.all_eq_true.mp hL _ (List.get_mem L i))
  choose f hf hstab hdim hsig hpos using hrow
  have hspan (i : Fin L.length) : middleSpace (f i) = rowSpan hp (L.get i) := rows_middle hp (hf i)
  have hsep (i j : Fin L.length) (P : First d)
      (h : movedSpace P (middleSpace (f i)) = middleSpace (f j)) : i = j := by
    have hs : (L.get i).sig = (L.get j).sig := (hsig i).symm.trans ((cubes_eq P h).trans (hsig j))
    have hn := ascending_nodup ha
    have hi : i.val < (L.map Row.sig).length := by rw [List.length_map]; exact i.isLt
    have hj : j.val < (L.map Row.sig).length := by rw [List.length_map]; exact j.isLt
    refine Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_)
    rw [List.getElem_map,List.getElem_map]
    exact hs
  let a : Fin L.length → Middle d e := fun i => ⟨middleSpace (f i),middle_finrank _⟩
  have hst (i : Fin L.length) : Nat.card (MulAction.stabilizer (First d) (a i)) =
      Nat.card {P : First d // movedSpace P (middleSpace (f i)) = middleSpace (f i)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
  have hG : Nat.card (First d) = framesCalc d d := (basis_count d).trans (framesCalc_eq d d).symm
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  have hw (i : Fin L.length) : dimT (a i).val = (L.get i).dim := (dimT_middle _).trans (hdim i)
  have hg := List.all_eq_true.mp hdiv _ (List.get_mem L i)
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hg
  have hh := mass_exact (G := First d) (fun E : Middle d e => pairWeight (dimT E.val))
    (fun P E => congrArg pairWeight (dimT_moved P E.val)) a (fun i => framesCalc d d / (L.get i).stab)
    (fun i j P hP => hsep i j P (congrArg Subtype.val hP))
    (fun i => by
      rw [hst,hG]
      exact (Nat.mul_le_mul_left _ (hstab i)).trans (Nat.div_mul_le_self _ _))
    (by
      have h1 := weight_sum d e
      have h2 : (∑ i, framesCalc d d / (L.get i).stab * pairWeight (dimT (a i).val)) =
          (L.map (Row.mass d)).sum := by
        simp only [hw]
        rw [← Fin.sum_univ_getElem]
        exact (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp [Row.mass]).symm
      rw [h2]
      omega) i (by rw [hw]; exact pairWeight_pos hg.2)
  rw [hst,hG,hspan] at hh
  refine Nat.eq_of_mul_eq_mul_left ?_ (hh.trans hg.1.symm)
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0,zero_mul] at hh
  have : 0 < Nat.card (First d) := Nat.card_pos
  omega

end Gruppen2048.Binary.Third.Witness
