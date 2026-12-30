module

public import Gruppen2048.CubicFoldMatrix
public import Gruppen2048.CubicRawSpan
public import Gruppen2048.CubicUnpack

/-! Abtastung aller linearen Abbildungen durch natürliche Zahlen.
Nach Wahl von Koordinaten auf dem Ziel entspricht jede lineare Abbildung
genau einer Matrix. Die Matrix wird zeilenweise als Bitvektor gelesen, so
dass Summen über Abbildungen zu Summen über Zahlenbereiche werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {U : Type} [AddCommGroup U] [Module F U] {i : ℕ}

/-! ### Matrix und Abbildung -/

/-- Eine Summe von Speichen nimmt auf einem Einheitsvektor den Wert der
zugehörigen Speiche an. -/
theorem sample_spoke_sum {k : ℕ} (u : Fin k → U) (l : Fin k) :
    (∑ t : Fin k, spoke t (u t)) (unit l) = u l := by
  rw [LinearMap.sum_apply]
  change ∑ t : Fin k, (unit l : Vec k) t • u t = u l
  refine (Finset.sum_eq_single l (fun t _ ht => ?_)
    (fun h => absurd (Finset.mem_univ l) h)).trans ?_
  · have h0 : (unit l : Vec k) t = 0 := by
      change (if l = t then (1 : F) else 0) = 0
      exact ite_eq_right (Ne.symm ht)
    exact (congrArg (fun c : F => c • u t) h0).trans (zero_smul F (u t))
  · have h1 : (unit l : Vec k) l = 1 := by
      change (if l = l then (1 : F) else 0) = 1
      exact ite_eq_left rfl
    exact (congrArg (fun c : F => c • u l) h1).trans (one_smul F (u l))

/-- Die Matrix von `e ∘ a` in zeilenweiser Anordnung. -/
def sampleVector (e : U ≃ₗ[F] Vec i) (k : ℕ) (a : Vec k →ₗ[F] U) :
    Vec (i*k) :=
  fun n => e (a (unit (finProdFinEquiv.symm n).2)) (finProdFinEquiv.symm n).1

/-- Die lineare Abbildung zu einer zeilenweise gelesenen Matrix. -/
noncomputable def sampleLinear (e : U ≃ₗ[F] Vec i) (k : ℕ) (v : Vec (i*k)) :
    Vec k →ₗ[F] U :=
  ∑ l : Fin k, spoke l (e.symm (fun j : Fin i => v (finProdFinEquiv (j,l))))

/-- Der Eintrag der Matrix in Zeile `j` und Spalte `l`. -/
theorem sampleVector_apply (e : U ≃ₗ[F] Vec i) {k : ℕ} (a : Vec k →ₗ[F] U)
    (j : Fin i) (l : Fin k) :
    sampleVector e k a (finProdFinEquiv (j,l)) = e (a (unit l)) j :=
  congrArg (fun p : Fin i × Fin k => e (a (unit p.2)) p.1)
    (finProdFinEquiv.symm_apply_apply (j,l))

/-- Der Wert auf einem Einheitsvektor ist die zugehörige Spalte. -/
theorem sampleLinear_unit (e : U ≃ₗ[F] Vec i) {k : ℕ} (v : Vec (i*k))
    (l : Fin k) :
    sampleLinear e k v (unit l) =
      e.symm (fun j : Fin i => v (finProdFinEquiv (j,l))) :=
  sample_spoke_sum
    (fun t : Fin k => e.symm (fun j : Fin i => v (finProdFinEquiv (j,t)))) l

/-- Aus ihrer Matrix erhält man die Abbildung zurück. -/
theorem sampleLinear_vector (e : U ≃ₗ[F] Vec i) {k : ℕ}
    (a : Vec k →ₗ[F] U) :
    sampleLinear e k (sampleVector e k a) = a := by
  refine Eq.trans ?_ (sum_spoke_unit a)
  change ∑ l : Fin k, spoke l
      (e.symm (fun j : Fin i => sampleVector e k a (finProdFinEquiv (j,l)))) =
    ∑ l : Fin k, spoke l (a (unit l))
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (fun j : Fin i => sampleVector e k a (finProdFinEquiv (j,l))) =
      e (a (unit l)) := by
    funext j
    exact sampleVector_apply e a j l
  have hs : e.symm (fun j : Fin i =>
      sampleVector e k a (finProdFinEquiv (j,l))) = a (unit l) :=
    (congrArg (fun v : Vec i => e.symm v) h).trans
      (e.symm_apply_apply (a (unit l)))
  exact congrArg (fun u : U => spoke l u) hs

/-- Aus ihrer Abbildung erhält man die Matrix zurück. -/
theorem sampleVector_linear (e : U ≃ₗ[F] Vec i) {k : ℕ} (v : Vec (i*k)) :
    sampleVector e k (sampleLinear e k v) = v := by
  funext n
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective n
  have h : e (sampleLinear e k v (unit l)) =
      (fun t : Fin i => v (finProdFinEquiv (t,l))) :=
    (congrArg (fun u : U => e u) (sampleLinear_unit e v l)).trans
      (e.apply_symm_apply _)
  exact (sampleVector_apply e (sampleLinear e k v) j l).trans (congrFun h j)

/-- Lineare Abbildungen entsprechen genau den zeilenweise gelesenen
Matrizen. -/
noncomputable def sampleEquiv (e : U ≃ₗ[F] Vec i) (k : ℕ) :
    (Vec k →ₗ[F] U) ≃ Vec (i*k) where
  toFun := sampleVector e k
  invFun := sampleLinear e k
  left_inv := fun a => sampleLinear_vector e a
  right_inv := fun v => sampleVector_linear e v

/-- Die Einträge der Matrix einer linearen Abbildung. -/
theorem sampleEquiv_apply (e : U ≃ₗ[F] Vec i) {k : ℕ} (a : Vec k →ₗ[F] U)
    (j : Fin i) (l : Fin k) :
    sampleEquiv e k a (finProdFinEquiv (j,l)) = e (a (unit l)) j :=
  sampleVector_apply e a j l

/-- Die Werte der Umkehrung auf den Einheitsvektoren. -/
theorem sampleEquiv_symm_unit (e : U ≃ₗ[F] Vec i) {k : ℕ} (v : Vec (i*k))
    (l : Fin k) :
    (sampleEquiv e k).symm v (unit l) =
      e.symm (fun j : Fin i => v (finProdFinEquiv (j,l))) :=
  sampleLinear_unit e v l

/-! ### Zeilen als Bitvektoren -/

/-- Die Zeile `j` beginnt bei Bit `k*j` der Zahl `r`. -/
def sampleRow (k r j : ℕ) : ℕ := r >>> (k*j)

/-- Die Bits einer Zeile sind die passenden Bits der ganzen Matrix. -/
theorem sampleRow_unpack (k r : ℕ) (j : Fin i) (l : Fin k) :
    unpack k (sampleRow k r j.val) l =
      unpack (i*k) r (finProdFinEquiv (j,l)) := by
  have hv : (finProdFinEquiv (j,l)).val = k*j.val + l.val := by
    rw [finProdFinEquiv_apply_val]
    exact Nat.add_comm _ _
  have hb : (r >>> (k*j.val)).testBit l.val =
      r.testBit (finProdFinEquiv (j,l)).val := by
    rw [Nat.testBit_shiftRight, hv]
  exact congrArg (fun b : Bool => if b then (1 : F) else 0) hb

/-- Die Zeilen von `r` sind die Koordinatenzeilen der Abbildung zu `r`. -/
theorem sampleRow_ok (e : U ≃ₗ[F] Vec i) (k r : ℕ) (j : Fin i) (l : Fin k) :
    unpack k (sampleRow k r j.val) l =
      e ((sampleEquiv e k).symm (unpack (i*k) r) (unit l)) j := by
  have h := sampleEquiv_apply e
    ((sampleEquiv e k).symm (unpack (i*k) r)) j l
  have h0 := congrFun
    ((sampleEquiv e k).apply_symm_apply (unpack (i*k) r))
    (finProdFinEquiv (j,l))
  exact (sampleRow_unpack k r j l).trans (h0.symm.trans h)

/-! ### Summen über alle Abbildungen -/

/-- Eine Summe über alle linearen Abbildungen läuft über die Zahlen
unterhalb von `2^(i*k)`. -/
theorem sample_sum (e : U ≃ₗ[F] Vec i) {k : ℕ} (w : (Vec k →ₗ[F] U) → ℕ)
    [Fintype (Vec k →ₗ[F] U)] :
    (∑ a, w a) =
      ((List.range (2^(i*k))).map
        (fun r => w ((sampleEquiv e k).symm (unpack (i*k) r)))).sum := by
  calc
    (∑ a, w a) = ∑ x : Vec (i*k), w ((sampleEquiv e k).symm x) :=
      ((sampleEquiv e k).symm.sum_comp w).symm
    _ = ((List.range (2^(i*k))).map
        (fun r => w ((sampleEquiv e k).symm (unpack (i*k) r)))).sum :=
      unpack_sum (i*k) (fun x => w ((sampleEquiv e k).symm x))

end Gruppen2048.Binary.Third.Pairing.Fold
