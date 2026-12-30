module

public import Gruppen2048.CentralBoundBasic

/-!
# Zentralisatorschranke aus Kernen, Bildern und Potenzen eines Basiswechsels

Zu jedem Vektor u wählen wir drei Endomorphismen r, s und t, die mit
allen Elementen des Zentralisators von g kommutieren. Das ist bei Polynomen
in g automatisch der Fall. Der Unterraum W enthält die bisher festgelegten
Vektoren und die jeweils angegebenen Potenzen von g auf diesen Vektoren.

Für den nächsten Faktor verwenden wir U = ker r und
L = (ker s + im t + W) ∩ U. Die Bedingungen lauten u ∈ U und u ∉ L.
Erreicht W am Ende den ganzen Raum, ist der letzte Stabilisator trivial.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ}

/-- Jeder mit g kommutierende Basiswechsel kommutiert auch mit f. -/
def CentralEnd (g : BasisChange d) (f : Module.End F (Vec d)) : Prop :=
  ∀ a : BasisChange d, Commute a g → Commute (a.toLinearMap : Module.End F (Vec d)) f

theorem centralEnd_aeval (g : BasisChange d) (p : Polynomial F) :
    CentralEnd g (Polynomial.aeval (g.toLinearMap : Module.End F (Vec d)) p) := by
  intro a ha
  have hc : Commute (a.toLinearMap : Module.End F (Vec d)) g.toLinearMap :=
    congrArg LinearEquiv.toLinearMap ha.eq
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    exact Commute.mul_right (Algebra.commutes r _).symm (hc.pow_right n)

theorem CentralEnd.stable_ker {g : BasisChange d} {f : Module.End F (Vec d)}
    {H : Subgroup (BasisChange d)} (hf : CentralEnd g f)
    (hH : H ≤ Subgroup.centralizer {g}) : StableSpace H f.ker := by
  intro a ha x hx
  have h := hf a (Subgroup.mem_centralizer_singleton_iff.mp (hH ha))
  have he : a (f x) = f (a x) := LinearMap.congr_fun h.eq x
  rw [LinearMap.mem_ker, ← he, LinearMap.mem_ker.mp hx, map_zero]

theorem CentralEnd.stable_range {g : BasisChange d} {f : Module.End F (Vec d)}
    {H : Subgroup (BasisChange d)} (hf : CentralEnd g f)
    (hH : H ≤ Subgroup.centralizer {g}) : StableSpace H f.range := by
  intro a ha x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  have h := hf a (Subgroup.mem_centralizer_singleton_iff.mp (hH ha))
  exact ⟨a y, LinearMap.congr_fun h.eq.symm y⟩

/-- Ein Vektor, die drei Endomorphismen und die Anzahl der zu verwendenden
Potenzen von g. Bei Länge m sind die Exponenten 0 bis m−1 gemeint. -/
structure CentralBlock (d : ℕ) where
  u : Vec d
  r : Module.End F (Vec d)
  s : Module.End F (Vec d)
  t : Module.End F (Vec d)
  len : ℕ := d

namespace CentralBlock

/-- Wahl dreier beliebiger Polynome für den aktuellen Vektor. -/
noncomputable def ofPolys (g : BasisChange d) (u : Vec d) (r s t : Polynomial F)
    (len : ℕ := d) : CentralBlock d where
  u := u
  r := Polynomial.aeval (g.toLinearMap : Module.End F (Vec d)) r
  s := Polynomial.aeval (g.toLinearMap : Module.End F (Vec d)) s
  t := Polynomial.aeval (g.toLinearMap : Module.End F (Vec d)) t
  len := len

/-- Standardwahl für einen zyklischen Block zum Polynom pᵐ. -/
noncomputable def ofPower (g : BasisChange d) (u : Vec d) (p : Polynomial F) (m : ℕ)
    (len : ℕ := d) : CentralBlock d :=
  ofPolys g u (p ^ m) (p ^ (m - 1)) p len

def Commuting (b : CentralBlock d) (g : BasisChange d) : Prop :=
  CentralEnd g b.r ∧ CentralEnd g b.s ∧ CentralEnd g b.t

@[simp] theorem ofPolys_commuting (g : BasisChange d) (u : Vec d) (r s t : Polynomial F)
    (len : ℕ) : (ofPolys g u r s t len).Commuting g :=
  ⟨centralEnd_aeval g r, centralEnd_aeval g s, centralEnd_aeval g t⟩

@[simp] theorem ofPower_commuting (g : BasisChange d) (u : Vec d) (p : Polynomial F)
    (m len : ℕ) : (ofPower g u p m len).Commuting g :=
  ofPolys_commuting _ _ _ _ _ _

variable (b : CentralBlock d)

def upper : Submodule F (Vec d) := b.r.ker

def lower (W : Submodule F (Vec d)) : Submodule F (Vec d) :=
  (b.s.ker ⊔ b.t.range ⊔ W) ⊓ b.upper

def powers (g : BasisChange d) : Submodule F (Vec d) :=
  Submodule.span F (Set.range fun j : Fin b.len ↦ (g ^ j.val) b.u)

def next (g : BasisChange d) (W : Submodule F (Vec d)) : Submodule F (Vec d) :=
  W ⊔ b.powers g

def step (W : Submodule F (Vec d)) : CentralStep d := ⟨b.u, b.upper, b.lower W⟩

end CentralBlock

/-- Der bisher erzeugte Unterraum ist schon punktweise festgelegt. -/
def FixesSpace (H : Subgroup (BasisChange d)) (W : Submodule F (Vec d)) : Prop :=
  ∀ a ∈ H, ∀ x ∈ W, a x = x

theorem FixesSpace.stable {H : Subgroup (BasisChange d)} {W : Submodule F (Vec d)}
    (h : FixesSpace H W) : StableSpace H W := by
  intro a ha x hx
  rwa [h a ha x hx]

theorem CentralBlock.valid {g : BasisChange d} {H : Subgroup (BasisChange d)}
    {W : Submodule F (Vec d)} (b : CentralBlock d) (hH : H ≤ Subgroup.centralizer {g})
    (hw : FixesSpace H W) (hc : b.Commuting g) (hu : b.u ∈ b.upper)
    (hl : b.u ∉ b.lower W) : (b.step W).Valid H := by
  have hU := hc.1.stable_ker hH
  have hL := (((hc.2.1.stable_ker hH).sup (hc.2.2.stable_range hH)).sup hw.stable).inf hU
  exact ⟨inf_le_right, hu, hl, hU, hL⟩

/-- Wer mit g kommutiert und u festhält, hält auch sämtliche verwendeten
Potenzen gʲu fest, und damit deren lineare Hülle. -/
theorem CentralBlock.fixes_next {g : BasisChange d} {H : Subgroup (BasisChange d)}
    {W : Submodule F (Vec d)} (b : CentralBlock d) (hH : H ≤ Subgroup.centralizer {g})
    (hw : FixesSpace H W) : FixesSpace ((b.step W).stabilizer H) (b.next g W) := by
  intro a ha
  obtain ⟨haH, hau⟩ := ((b.step W).mem_stabilizer H a).mp ha
  change a b.u = b.u at hau
  have hcomm := Subgroup.mem_centralizer_singleton_iff.mp (hH haH)
  have he : b.next g W ≤ a.toLinearMap.eqLocus LinearMap.id := by
    refine sup_le (hw a haH) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    change a ((g ^ j.val) b.u) = (g ^ j.val) b.u
    rw [← mul_apply_eq_comp, (hcomm.pow_right _).eq, mul_apply_eq_comp, hau]
  exact fun _ hx ↦ he hx

/-- Ein gültiges Zertifikat endet mit dem ganzen Raum. Die einzelnen
Schritte erfordern nur Kommutierung und zwei Unterraumtests. -/
def BlockChain (g : BasisChange d) (W : Submodule F (Vec d)) : List (CentralBlock d) → Prop
  | [] => W = ⊤
  | b :: xs => b.Commuting g ∧ b.u ∈ b.upper ∧ b.u ∉ b.lower W ∧
      BlockChain g (b.next g W) xs

def blockSteps (g : BasisChange d) (W : Submodule F (Vec d)) :
    List (CentralBlock d) → List (CentralStep d)
  | [] => []
  | b :: xs => b.step W :: blockSteps g (b.next g W) xs

noncomputable def blockBound (g : BasisChange d) (W : Submodule F (Vec d))
    (xs : List (CentralBlock d)) : ℕ :=
  ((blockSteps g W xs).map CentralStep.factor).prod

@[simp] theorem blockBound_nil (g : BasisChange d) (W : Submodule F (Vec d)) :
    blockBound g W [] = 1 := rfl

theorem blockBound_cons (g : BasisChange d) (W : Submodule F (Vec d)) (b : CentralBlock d)
    (xs : List (CentralBlock d)) :
    blockBound g W (b :: xs) =
      (2 ^ Module.finrank F b.upper - 2 ^ Module.finrank F (b.lower W)) *
        blockBound g (b.next g W) xs := rfl

theorem BlockChain.toCentralChain {g : BasisChange d} {W : Submodule F (Vec d)}
    {H : Subgroup (BasisChange d)} {xs : List (CentralBlock d)} (h : BlockChain g W xs)
    (hH : H ≤ Subgroup.centralizer {g}) (hw : FixesSpace H W) :
    CentralChain H (blockSteps g W xs) := by
  induction xs generalizing H W with
  | nil =>
    change W = ⊤ at h
    change H = ⊥
    rw [h] at hw
    apply (Subgroup.eq_bot_iff_forall H).mpr
    intro a ha
    exact LinearEquiv.ext fun x ↦ hw a ha x Submodule.mem_top
  | cons b xs ih =>
    obtain ⟨hc, hu, hl, hxs⟩ := h
    exact ⟨b.valid hH hw hc hu hl,
      ih hxs (le_trans inf_le_left hH) (b.fixes_next hH hw)⟩

/-- Obere Schranke für die Zentralisatorordnung aus den Dimensionen der
angegebenen Unterräume. Es wird keine Blockzerlegung vorausgesetzt. -/
theorem centralizer_bound (g : BasisChange d) (xs : List (CentralBlock d))
    (h : BlockChain g ⊥ xs) :
    Nat.card (Subgroup.centralizer {g}) ≤ blockBound g ⊥ xs := by
  have h0 : FixesSpace (Subgroup.centralizer {g}) ⊥ := by
    intro a _ x hx
    rw [(Submodule.mem_bot F).mp hx, map_zero]
  exact central_chain_bound _ _ (h.toCentralChain le_rfl h0)

/-- Direkte Verwendung der Schranke in der Bedingung von ClassList.bound. -/
theorem centralizer_weight_bound (g : BasisChange d) (xs : List (CentralBlock d))
    (h : BlockChain g ⊥ xs) (w : ℕ) (hw : w * blockBound g ⊥ xs ≤ frames d d) :
    w * Nat.card (Subgroup.centralizer {g}) ≤ frames d d :=
  (Nat.mul_le_mul_left w (centralizer_bound g xs h)).trans hw

/-!
## Berechnung mit Spaltenräumen

Der Raum I = s(im t + W) hat eine Erzeugerliste aus den Spalten von st
und den Bildern der bereits gewählten Potenzen unter s. Für den Raum A
im doppelten Zielraum nimmt man die Spalten von (r,s) und die Vektoren
(0,v) für die Erzeuger v von I. Somit erfordern die folgenden Rangtests
keine vorgegebenen Basen von Kernen oder Schnitten.
-/

namespace CentralBlock

variable (b : CentralBlock d) (W : Submodule F (Vec d))

def imageSpace : Submodule F (Vec d) := (b.t.range ⊔ W).map b.s

def vertical : Submodule F (Vec d × Vec d) :=
  (⊥ : Submodule F (Vec d)).prod (b.imageSpace W)

def jointSpace : Submodule F (Vec d × Vec d) :=
  (b.r.prod b.s).range ⊔ b.vertical W

theorem imageSpace_eq :
    b.imageSpace W = (b.s.comp b.t).range ⊔ W.map b.s := by
  rw [imageSpace, Submodule.map_sup, LinearMap.range_comp]

theorem lower_eq_comap :
    b.lower W = (b.vertical W).comap (b.r.prod b.s) := by
  have he : b.s.ker ⊔ b.t.range ⊔ W = (b.imageSpace W).comap b.s := by
    rw [imageSpace, Submodule.comap_map_eq, sup_assoc, sup_comm]
  rw [lower, he]
  ext v
  change (b.s v ∈ b.imageSpace W ∧ b.r v = 0) ↔
    (b.r v ∈ (⊥ : Submodule F (Vec d)) ∧ b.s v ∈ b.imageSpace W)
  rw [Submodule.mem_bot, and_comm]

theorem upper_finrank : Module.finrank F b.upper = d - Module.finrank F b.r.range := by
  have h := b.r.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  unfold upper
  omega

private theorem comap_rank {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : Vec d →ₗ[F] V) (Y : Submodule F V) :
    Module.finrank F (Y.comap f) + Module.finrank F ↥(f.range ⊔ Y) =
      d + Module.finrank F Y := by
  have h := (f.comp (Y.comap f).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq,
    LinearMap.ker_comp, (Submodule.comapSubtypeEquivOfLe (f.ker_le_comap (p := Y))).finrank_eq] at h
  have hdim := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq f.range Y
  omega

theorem lower_finrank :
    Module.finrank F (b.lower W) =
      d + Module.finrank F (b.imageSpace W) - Module.finrank F (b.jointSpace W) := by
  have h := comap_rank (b.r.prod b.s) (b.vertical W)
  have hv : Module.finrank F (b.vertical W) = Module.finrank F (b.imageSpace W) := by
    rw [vertical, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot,
      zero_add]
  rw [← b.lower_eq_comap W, hv] at h
  exact (Nat.sub_eq_of_eq_add h.symm).symm

private theorem outside_iff (S : Submodule F (Vec d)) (x : Vec d) :
    x ∉ S ↔ Module.finrank F S < Module.finrank F ↥(S ⊔ Submodule.span F {x}) := by
  constructor
  · intro hx
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hx ((Submodule.span_singleton_le_iff_mem x S).mp (le_sup_right.trans he.ge))
  · intro h hx
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x S).mpr hx)] at h
    exact (lt_irrefl _) h

theorem rank_test :
    (b.u ∈ b.upper ∧ b.u ∉ b.lower W) ↔
      b.r b.u = 0 ∧ Module.finrank F (b.imageSpace W) <
        Module.finrank F ↥(b.imageSpace W ⊔ Submodule.span F {b.s b.u}) := by
  rw [← outside_iff, lower_eq_comap]
  change (b.r b.u = 0 ∧ ¬(b.r b.u ∈ (⊥ : Submodule F (Vec d)) ∧
    b.s b.u ∈ b.imageSpace W)) ↔ _
  rw [Submodule.mem_bot]
  exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h.2 ⟨h.1, h'⟩⟩,
    fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.2⟩⟩

end CentralBlock

/-- Prüfung mit einem Nulltest, einem Rangzuwachs je Schritt und einem
abschließenden Test, ob der erzeugte Raum die volle Dimension erreicht. -/
def RankChain (g : BasisChange d) (W : Submodule F (Vec d)) : List (CentralBlock d) → Prop
  | [] => Module.finrank F W = d
  | b :: xs => b.Commuting g ∧ b.r b.u = 0 ∧
      Module.finrank F (b.imageSpace W) <
        Module.finrank F ↥(b.imageSpace W ⊔ Submodule.span F {b.s b.u}) ∧
      RankChain g (b.next g W) xs

theorem blockChain_iff_ranks (g : BasisChange d) (W : Submodule F (Vec d))
    (xs : List (CentralBlock d)) : BlockChain g W xs ↔ RankChain g W xs := by
  induction xs generalizing W with
  | nil =>
    rw [BlockChain, RankChain]
    constructor
    · rintro rfl
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  | cons b xs ih =>
    rw [BlockChain, RankChain, ih]
    apply and_congr_right
    intro _
    rw [← and_assoc, b.rank_test, and_assoc]

theorem blockBound_rank_cons (g : BasisChange d) (W : Submodule F (Vec d)) (b : CentralBlock d)
    (xs : List (CentralBlock d)) :
    blockBound g W (b :: xs) =
      (2 ^ (d - Module.finrank F b.r.range) -
        2 ^ (d + Module.finrank F (b.imageSpace W) - Module.finrank F (b.jointSpace W))) *
      blockBound g (b.next g W) xs := by
  rw [blockBound_cons, b.upper_finrank, b.lower_finrank]

theorem centralizer_rank_bound (g : BasisChange d) (xs : List (CentralBlock d))
    (h : RankChain g ⊥ xs) :
    Nat.card (Subgroup.centralizer {g}) ≤ blockBound g ⊥ xs :=
  centralizer_bound g xs ((blockChain_iff_ranks g ⊥ xs).mpr h)

end Gruppen2048.Binary
