module

public import Gruppen2048.Conjugacy

/-!
# Rangproben zur Trennung von Konjugationsklassen

Eine Probe ist ein Polynom über `F`, gegeben durch seine Koeffizientenliste mit
dem niedrigsten Grad zuerst. Ausgewertet an `g` liefert sie einen linearen
Operator, dessen Kerndimension nur von der Konjugationsklasse von `g` abhängt.

Verschiedene Signaturen beweisen also Nichtkonjugiertheit. Dieses Kriterium ist
hinreichend, aber nicht notwendig, siehe `separation_not_necessary`.

Typische Verwendung für konkrete Listen:

* Jede Signatur wird mit `probeSignature_eq_of_counts` (etwa per
  `decide +kernel`) oder mit `probeSignature_eq_of_forall₂` und eigenen
  Hilfssätzen bestätigt.
* Die Bedingung `sigs.Nodup` an die geschlossene Signaturliste wird mit
  `decide +kernel` geprüft.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ}

/-! ## Auswertung einer Probe -/

/-- Auswertung des Polynoms `p` an `g`, angewandt auf `x`, im Horner-Schema.
Die Koeffizienten stehen mit dem niedrigsten Grad zuerst. -/
def probeFun (g : BasisChange d) : List F → Vec d → Vec d
  | [], _ => 0
  | c :: cs, x => c • x + g (probeFun g cs x)

theorem probeFun_nil (g : BasisChange d) (x : Vec d) :
    probeFun g [] x = 0 := rfl

theorem probeFun_cons (g : BasisChange d) (c : F) (cs : List F) (x : Vec d) :
    probeFun g (c :: cs) x = c • x + g (probeFun g cs x) := rfl

theorem probeFun_add (g : BasisChange d) (p : List F) (x y : Vec d) :
    probeFun g p (x + y) = probeFun g p x + probeFun g p y := by
  induction p with
  | nil => exact (add_zero (0 : Vec d)).symm
  | cons c cs ih =>
    rw [probeFun_cons, probeFun_cons, probeFun_cons, ih, map_add, smul_add]
    exact add_add_add_comm _ _ _ _

theorem probeFun_smul (g : BasisChange d) (p : List F) (a : F) (x : Vec d) :
    probeFun g p (a • x) = a • probeFun g p x := by
  induction p with
  | nil => exact (smul_zero a).symm
  | cons c cs ih =>
    rw [probeFun_cons, probeFun_cons, ih, map_smul, smul_add, smul_comm c a x]

/-- Die Probe als lineare Abbildung. -/
def probe (g : BasisChange d) (p : List F) : Vec d →ₗ[F] Vec d where
  toFun := probeFun g p
  map_add' := probeFun_add g p
  map_smul' := probeFun_smul g p

theorem mem_probe_ker (g : BasisChange d) (p : List F) (x : Vec d) :
    x ∈ LinearMap.ker (probe g p) ↔ probeFun g p x = 0 :=
  LinearMap.mem_ker

/-! ## Verhalten unter Konjugation -/

/-- Konjugierte Elemente werden durch einen Basiswechsel verflochten. -/
theorem exists_intertwiner {g h : BasisChange d} (hc : IsConj g h) :
    ∃ s : BasisChange d, ∀ x, h (s x) = s (g x) := by
  obtain ⟨s, hs⟩ := isConj_iff.mp hc
  have h1 : h * s = s * g := by
    rw [← hs, inv_mul_cancel_right]
  exact ⟨s, fun x => DFunLike.congr_fun h1 x⟩

/-- Eine Verflechtung von `g` und `h` verflicht auch alle Proben. -/
theorem probeFun_semiconj {g h s : BasisChange d}
    (hs : ∀ x, h (s x) = s (g x)) (p : List F) (x : Vec d) :
    probeFun h p (s x) = s (probeFun g p x) := by
  induction p with
  | nil => exact (map_zero s).symm
  | cons c cs ih =>
    rw [probeFun_cons, probeFun_cons, ih, hs, map_add, map_smul]

/-- Für konjugierte `g` und `h` sind alle Probenoperatoren durch dieselbe
lineare Äquivalenz konjugiert. -/
theorem probe_conj {g h : BasisChange d} (hc : IsConj g h) :
    ∃ s : BasisChange d, ∀ p : List F,
      probe h p = s.toLinearMap ∘ₗ probe g p ∘ₗ s.symm.toLinearMap := by
  obtain ⟨s, hs⟩ := exists_intertwiner hc
  refine ⟨s, fun p => LinearMap.ext fun x => ?_⟩
  change probeFun h p x = s (probeFun g p (s.symm x))
  rw [← probeFun_semiconj hs p, LinearEquiv.apply_symm_apply]

/-- Die Verflechtung schränkt sich zu einer linearen Äquivalenz der Kerne ein. -/
def probeKerConj {g h : BasisChange d} (s : BasisChange d)
    (hs : ∀ x, h (s x) = s (g x)) (p : List F) :
    LinearMap.ker (probe g p) ≃ₗ[F] LinearMap.ker (probe h p) where
  toFun x := ⟨s x.1, (mem_probe_ker h p _).mpr (by
    rw [probeFun_semiconj hs p, (mem_probe_ker g p x.1).mp x.2, map_zero])⟩
  invFun y := ⟨s.symm y.1, (mem_probe_ker g p _).mpr (by
    apply s.injective
    rw [← probeFun_semiconj hs p, LinearEquiv.apply_symm_apply,
      (mem_probe_ker h p y.1).mp y.2, map_zero])⟩
  map_add' x y := Subtype.ext (map_add s x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul s c x.1)
  left_inv x := Subtype.ext (s.symm_apply_apply x.1)
  right_inv y := Subtype.ext (s.apply_symm_apply y.1)

/-- Die Kerndimension einer Probe. -/
noncomputable def probeNullity (g : BasisChange d) (p : List F) : ℕ :=
  Module.finrank F (LinearMap.ker (probe g p))

/-- Die Kerndimension ist konjugationsinvariant. -/
theorem probeNullity_isConj {g h : BasisChange d} (hc : IsConj g h)
    (p : List F) : probeNullity g p = probeNullity h p := by
  obtain ⟨s, hs⟩ := exists_intertwiner hc
  exact (probeKerConj s hs p).finrank_eq

/-! ## Signaturen -/

/-- Die Signatur von `g`: die Kerndimensionen aller Proben aus `ps`. -/
noncomputable def probeSignature (ps : List (List F)) (g : BasisChange d) :
    List ℕ :=
  ps.map (probeNullity g)

/-- Konjugierte Elemente haben gleiche Signaturen. -/
theorem probeSignature_isConj (ps : List (List F)) {g h : BasisChange d}
    (hc : IsConj g h) : probeSignature ps g = probeSignature ps h := by
  unfold probeSignature
  exact List.map_congr_left (fun p _ => probeNullity_isConj hc p)

/-- Gliedweise bestätigte Werte ergeben die ganze Bildliste. -/
theorem map_eq_of_forall₂ {α β : Type*} (f : α → β) {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => f x = y) xs ys) : xs.map f = ys := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => exact congrArg₂ List.cons hxy ih

/-- Eine Signatur darf durch einzelne Hilfssätze je Probe bestätigt werden. -/
theorem probeSignature_eq_of_forall₂ {ps : List (List F)} {g : BasisChange d}
    {rs : List ℕ}
    (h : List.Forall₂ (fun p r => probeNullity g p = r) ps rs) :
    probeSignature ps g = rs :=
  map_eq_of_forall₂ (probeNullity g) h

/-! ## Bestätigung durch Abzählen -/

/-- Die Anzahl der Kernvektoren einer Probe, in entscheidbarer Form. -/
def probeCount (g : BasisChange d) (p : List F) : ℕ :=
  (Finset.univ.filter (fun x : Vec d => probeFun g p x = 0)).card

theorem natCard_probe_ker (g : BasisChange d) (p : List F) :
    Nat.card (LinearMap.ker (probe g p)) = 2 ^ probeNullity g p := by
  change _ = 2 ^ Module.finrank F (LinearMap.ker (probe g p))
  have e := (Module.finBasis F (LinearMap.ker (probe g p))).equivFun
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- Der Kern hat genau `2 ^ r` Elemente, wobei `r` seine Dimension ist. -/
theorem probeCount_eq (g : BasisChange d) (p : List F) :
    probeCount g p = 2 ^ probeNullity g p := by
  have e : LinearMap.ker (probe g p) ≃ {x : Vec d // probeFun g p x = 0} :=
    Equiv.subtypeEquivRight (fun x => mem_probe_ker g p x)
  have h : Nat.card (LinearMap.ker (probe g p)) =
      (Finset.univ.filter (fun x : Vec d => probeFun g p x = 0)).card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h.symm.trans (natCard_probe_ker g p)

/-- Bestätigung einer einzelnen Kerndimension durch Abzählen. -/
theorem probeNullity_eq_of_count {g : BasisChange d} {p : List F} {r : ℕ}
    (h : probeCount g p = 2 ^ r) : probeNullity g p = r :=
  Nat.pow_right_injective (le_refl 2) ((probeCount_eq g p).symm.trans h)

/-- Bestätigung einer ganzen Signatur durch Abzählen. Für konkrete Daten ist die
Voraussetzung entscheidbar. -/
theorem probeSignature_eq_of_counts {ps : List (List F)} {g : BasisChange d}
    {rs : List ℕ}
    (h : ps.map (probeCount g) = rs.map (fun r : ℕ => (2 : ℕ) ^ r)) :
    probeSignature ps g = rs := by
  have h' : (probeSignature ps g).map (fun r : ℕ => (2 : ℕ) ^ r) =
      rs.map (fun r : ℕ => (2 : ℕ) ^ r) := by
    rw [← h]
    unfold probeSignature
    rw [List.map_map]
    exact List.map_congr_left (fun p _ => (probeCount_eq g p).symm)
  exact List.map_injective_iff.mpr (Nat.pow_right_injective (le_refl 2)) h'

/-! ## Paarweise Nichtkonjugiertheit -/

/-- Allgemeines Kriterium: Trennt eine beliebige Konjugationsinvariante die
Listeneinträge, so sind diese paarweise nicht konjugiert. -/
theorem pairwise_not_isConj_of_invariant {σ : Type*} (inv : BasisChange d → σ)
    (hinv : ∀ g h : BasisChange d, IsConj g h → inv g = inv h)
    (xs : List (BasisChange d × ℕ))
    (hn : (xs.map (fun x => inv x.1)).Nodup) :
    xs.Pairwise (fun x y => ¬ IsConj x.1 y.1) := by
  have hp : xs.Pairwise (fun x y => inv x.1 ≠ inv y.1) :=
    List.pairwise_map.mp hn
  exact hp.imp (fun hne hc => hne (hinv _ _ hc))

/-- Hauptsatz: `sigs` enthält die bestätigten Signaturen der Einträge von `xs`.
Sind sie paarweise verschieden, so sind die Vertreter paarweise nicht
konjugiert. Für eine geschlossene Liste folgt `hn` mit `decide +kernel`. -/
theorem pairwise_not_isConj_of_signatures (ps : List (List F))
    (xs : List (BasisChange d × ℕ)) (sigs : List (List ℕ))
    (hsig : List.Forall₂
      (fun (x : BasisChange d × ℕ) (s : List ℕ) => probeSignature ps x.1 = s)
      xs sigs)
    (hn : sigs.Nodup) :
    xs.Pairwise (fun x y => ¬ IsConj x.1 y.1) := by
  have hm : xs.map (fun x => probeSignature ps x.1) = sigs :=
    map_eq_of_forall₂ (fun x : BasisChange d × ℕ => probeSignature ps x.1) hsig
  apply pairwise_not_isConj_of_invariant (probeSignature ps)
    (fun _ _ hc => probeSignature_isConj ps hc) xs
  rw [hm]
  exact hn

/-- Variante, bei der jeder Eintrag direkt mit seiner Signatur gepaart ist. -/
theorem pairwise_not_isConj_of_paired (ps : List (List F))
    (zs : List ((BasisChange d × ℕ) × List ℕ))
    (hz : ∀ z ∈ zs, probeSignature ps z.1.1 = z.2)
    (hn : (zs.map Prod.snd).Nodup) :
    (zs.map Prod.fst).Pairwise (fun x y => ¬ IsConj x.1 y.1) := by
  have hm : (zs.map Prod.fst).map (fun x => probeSignature ps x.1) =
      zs.map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left (fun z hmem => hz z hmem)
  apply pairwise_not_isConj_of_invariant (probeSignature ps)
    (fun _ _ hc => probeSignature_isConj ps hc) (zs.map Prod.fst)
  rw [hm]
  exact hn

/-- Aufbau einer `ClassList`, deren paarweise Bedingung aus Signaturen folgt. -/
theorem ClassList.of_signatures (ps : List (List F))
    (xs : List (BasisChange d × ℕ)) (sigs : List (List ℕ))
    (hsig : List.Forall₂
      (fun (x : BasisChange d × ℕ) (s : List ℕ) => probeSignature ps x.1 = s)
      xs sigs)
    (hn : sigs.Nodup)
    (hbound : ∀ x ∈ xs,
      x.2 * Nat.card (Subgroup.centralizer ({x.1} : Set (BasisChange d))) ≤
        frames d d)
    (htotal : (xs.map Prod.snd).sum = frames d d) :
    ClassList xs where
  pairwise := pairwise_not_isConj_of_signatures ps xs sigs hsig hn
  bound := hbound
  total := htotal

/-- Die Trennung durch eine gegebene Probenfamilie ist nicht notwendig: Die leere
Familie trennt `1` und `g ≠ 1` nicht, obwohl beide nicht konjugiert sind. -/
theorem separation_not_necessary {g : BasisChange d} (hg : g ≠ 1) :
    ([(1, 0), (g, 0)] : List (BasisChange d × ℕ)).Pairwise
        (fun x y => ¬ IsConj x.1 y.1) ∧
      ¬ (([(1, 0), (g, 0)] : List (BasisChange d × ℕ)).map
        (fun x => probeSignature [] x.1)).Nodup := by
  constructor
  · apply List.pairwise_pair.mpr
    intro hc
    have hc' : IsConj (1 : BasisChange d) g := hc
    obtain ⟨s, hs⟩ := isConj_iff.mp hc'
    apply hg
    rw [← hs, mul_one, mul_inv_cancel]
  · intro hn
    change ([[], []] : List (List ℕ)).Nodup at hn
    exact absurd hn (by decide)

end Gruppen2048.Binary
