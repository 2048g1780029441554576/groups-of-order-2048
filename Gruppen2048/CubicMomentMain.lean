module

public import Gruppen2048.CubicMomentList
public import Gruppen2048.CubicMomentCover

/-! Vollständigkeit einer Vertreterliste der Zeilenräume mit dim T(E) ≥ 2
aus den ersten drei Momenten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment

variable {d e f h : ℕ}

/-- Zahl der geordneten unabhängigen Paare in einem t-dimensionalen Raum. -/
def pairWeight (t : ℕ) : ℕ := (2^t-1)*(2^t-2)

theorem pairWeight_add (t : ℕ) : pairWeight t + 3*2^t = 2^(2*t) + 2 := by
  have h1 : 2^(2*t) = 2^t*2^t := by rw [two_mul,pow_add]
  have h2 : 1 ≤ 2^t := Nat.one_le_two_pow
  rw [pairWeight,h1]
  rcases Nat.lt_or_ge (2^t) 2 with h3 | h3
  · have : 2^t = 1 := by omega
    rw [this]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
    rw [hk,show 2+k-1 = k+1 by omega,Nat.add_sub_cancel_left]
    ring

theorem pairWeight_pos {t : ℕ} (ht : 2 ≤ t) : pairWeight t ≠ 0 := by
  have hh : 2^2 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
  exact Nat.mul_ne_zero (by omega) (by omega)

/-- Die Masse der geordneten unabhängigen Lösungspaare. -/
theorem weight_sum (d f : ℕ) :
    (∑ᶠ E : Middle d f, pairWeight (dimT E.val)) + 3*moment d f 1 =
      moment d f 2 + 2*moment d f 0 := by
  classical
  let : Fintype (Middle d f) := Fintype.ofFinite _
  simp only [moment,finsum_eq_sum_of_fintype,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [one_mul,zero_mul,pow_zero,mul_one,pairWeight_add]

/-- Auflösung der Rekursion nach dem obersten Moment. -/
theorem moment_step (d e h : ℕ) :
    (∑ f ∈ Finset.range e, frames e f * 2^(h*(e-f)*(d+1)) * moment d f h) +
      frames e e * moment d e h = total d e h := by
  rw [total_eq,Finset.sum_range_succ,Nat.sub_self,mul_zero,zero_mul,pow_zero,mul_one]

instance first_finite (d : ℕ) : Finite (First d) :=
  Finite.of_injective (fun P : First d => (P : Vec d → Vec d)) DFunLike.coe_injective

instance middleAction (d f : ℕ) : MulAction (First d) (Middle d f) where
  smul P E := ⟨movedSpace P E.val,(movedSpace_dim P E.val).trans E.property⟩
  one_smul E := Subtype.ext (movedSpace_one E.val)
  mul_smul P Q E := Subtype.ext (movedSpace_mul P Q E.val)

theorem middle_smul (P : First d) (E : Middle d f) : (P • E).val = movedSpace P E.val := rfl

/-- Vollständigkeitssatz: Getrennte Vertreter `r i` mit unteren Schranken
`c i` ihrer Bahnlängen, deren Masse die Momentensumme erreicht, treffen jeden
Zeilenraum mit mindestens zweidimensionalem Lösungsraum. -/
theorem middle_cover {I : Type} [Fintype I] (r : I → Middle d f) (c : I → ℕ)
    (hsep : ∀ i j (P : First d), movedSpace P (r i).val = (r j).val → i = j)
    (hc : ∀ i, c i * Nat.card {P : First d // movedSpace P (r i).val = (r i).val} ≤ frames d d)
    (hsum : moment d f 2 + 2*moment d f 0 ≤
      (∑ i, c i * pairWeight (dimT (r i).val)) + 3*moment d f 1)
    (E : Submodule F (Coeffs d)) (hE : Module.finrank F E = f) (ht : 2 ≤ dimT E) :
    ∃ i, ∃ P : First d, movedSpace P (r i).val = E := by
  obtain ⟨i,P,hP⟩ := orbit_cover (G := First d) (fun E : Middle d f => pairWeight (dimT E.val))
    (fun P E => congrArg pairWeight (dimT_moved P E.val)) r c
    (fun i j P hP => hsep i j P (congrArg Subtype.val hP))
    (fun i => by
      have he : Nat.card (MulAction.stabilizer (First d) (r i)) =
          Nat.card {P : First d // movedSpace P (r i).val = (r i).val} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun P =>
          ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
      rw [he,show Nat.card (First d) = frames d d from basis_count d]
      exact hc i)
    (by have hw := weight_sum d f; omega) ⟨E,hE⟩ (pairWeight_pos ht)
  exact ⟨i,P,congrArg Subtype.val hP⟩

/-- Dieselbe Aussage für Familien. -/
theorem family_cover {I : Type} [Fintype I] (r : I → Family d e) (c : I → ℕ)
    (hsep : ∀ i j (P : First d), movedSpace P (middleSpace (r i)) = middleSpace (r j) → i = j)
    (hc : ∀ i, c i * Nat.card {P : First d //
      movedSpace P (middleSpace (r i)) = middleSpace (r i)} ≤ frames d d)
    (hsum : moment d e 2 + 2*moment d e 0 ≤
      (∑ i, c i * pairWeight (Module.finrank F (solveSpace (r i)))) + 3*moment d e 1)
    (s : Family d e) (hs : 2 ≤ Module.finrank F (solveSpace s)) :
    ∃ i, ∃ P : First d, movedSpace P (middleSpace (r i)) = middleSpace s :=
  middle_cover (fun i => ⟨middleSpace (r i),middle_finrank _⟩) c hsep hc
    (by simpa only [dimT_middle] using hsum) _ (middle_finrank s) ((dimT_middle s).symm ▸ hs)

/-- Quadratabbildung vom Rang r in Normalform. -/
def diagCode (e r : ℕ) : ℕ := (List.range r).foldr (fun a b => 2^(a+e*a) ||| b) 0

/-- Gesamtzahl als reine Listenrechnung. -/
def totalCalc (d m h e : ℕ) (tt : List (List ℕ)) (L : List (List ℕ)) : ℕ :=
  ((List.range (h+1)).map fun r => framesCalc h r / framesCalc r r * framesCalc e r *
    systemSum d m h e tt (diagCode e r) L).sum

def rankCheck (h e : ℕ) : Bool :=
  (List.range (h+1)).all fun r => Nat.blt e r || Nat.beq (bitRank (columnCodes h e (diagCode e r))) r

theorem total_value {m : ℕ} {ps : Places} (hp : GoodPlaces d m ps) {L : List (List ℕ)}
    (hL : goodSpaces (h*e) L = true) (hr : rankCheck h e = true) :
    total d e h = totalCalc d m h e (wideTable d h ps) L := by
  rw [total_calc hp hL (diagCode e) (fun r hrh hre => by
    have hh := List.all_eq_true.mp hr r (List.mem_range.mpr (Nat.lt_succ_of_le hrh))
    rw [Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq] at hh
    exact hh.resolve_left (by omega)),totalCalc,← Pairing.sum_range_list]
  simp only [rankCount,framesCalc_eq]

end Gruppen2048.Binary.Third.Moment
