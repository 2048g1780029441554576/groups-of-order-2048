module

public import Gruppen2048.Marked
public import Gruppen2048.CyclicLift
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Hebung eines markierungstreuen Basiswechsels zu einem Isomorphismus
der zugehörigen zentralen Erweiterungen mit zyklischem Kern. -/

@[expose] public section

namespace Gruppen2048.MarkedLift

open Gruppen2048.Binary
open scoped commutatorElement

/-! ### Zyklische Kerne -/

/-- Zwei zyklische Untergruppen mit Erzeugern gleicher Ordnung sind isomorph,
und zwar so, dass jede Potenz von `t` auf dieselbe Potenz von `s` geht. -/
theorem exists_cyclic_equiv {G H : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : Subgroup H} {t : G} {s : H}
    (hK : K = Subgroup.zpowers t) (hL : L = Subgroup.zpowers s)
    (ho : orderOf t = orderOf s) :
    ∃ a : K ≃* L, ∀ (n : ℤ) (k : K), (k : G) = t ^ n → (a k : H) = s ^ n := by
  have key : ∀ m n : ℤ, t ^ m = t ^ n ↔ s ^ m = s ^ n := by
    intro m n
    rw [zpow_eq_zpow_iff_modEq, zpow_eq_zpow_iff_modEq, ho]
  have mt : ∀ n : ℤ, t ^ n ∈ K := by
    intro n
    rw [hK]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) n
  have ms : ∀ n : ℤ, s ^ n ∈ L := by
    intro n
    rw [hL]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers s) n
  have hx : ∀ k : K, ∃ n : ℤ, t ^ n = (k : G) := by
    intro k
    have hk : (k : G) ∈ Subgroup.zpowers t := hK.le k.2
    exact Subgroup.mem_zpowers_iff.mp hk
  have hy : ∀ l : L, ∃ n : ℤ, s ^ n = (l : H) := by
    intro l
    have hk : (l : H) ∈ Subgroup.zpowers s := hL.le l.2
    exact Subgroup.mem_zpowers_iff.mp hk
  choose f hf using hx
  choose g hg using hy
  refine ⟨{
    toFun := fun k => ⟨s ^ f k, ms _⟩
    invFun := fun l => ⟨t ^ g l, mt _⟩
    left_inv := fun k => Subtype.ext (by
      have h := (key (g ⟨s ^ f k, ms _⟩) (f k)).mpr (hg ⟨s ^ f k, ms _⟩)
      exact h.trans (hf k))
    right_inv := fun l => Subtype.ext (by
      have h := (key (f ⟨t ^ g l, mt _⟩) (g l)).mp (hf ⟨t ^ g l, mt _⟩)
      exact h.trans (hg l))
    map_mul' := fun k k' => Subtype.ext (by
      have h : t ^ f (k * k') = t ^ (f k + f k') := by
        rw [zpow_add, hf (k * k'), hf k, hf k', Subgroup.coe_mul]
      exact ((key _ _).mp h).trans (zpow_add s _ _)) }, ?_⟩
  intro n k hk
  exact (key (f k) n).mp ((hf k).trans hk)

/-! ### Der induzierte Isomorphismus der Quotienten -/

/-- Ein Basiswechsel in multiplikativer Schreibweise. -/
noncomputable def basisMul {d : ℕ} (g : BasisChange d) :
    Multiplicative (Vec d) ≃* Multiplicative (Vec d) where
  toFun x := Multiplicative.ofAdd (g x.toAdd)
  invFun x := Multiplicative.ofAdd (g.symm x.toAdd)
  left_inv x := by
    have h := congrArg (fun v => Multiplicative.ofAdd v) (g.symm_apply_apply x.toAdd)
    exact h
  right_inv x := by
    have h := congrArg (fun v => Multiplicative.ofAdd v) (g.apply_symm_apply x.toAdd)
    exact h
  map_mul' x y := by
    have h := congrArg (fun v => Multiplicative.ofAdd v) (map_add g x.toAdd y.toAdd)
    exact h

/-- Der von einem Basiswechsel induzierte Isomorphismus der Quotienten
nach den Kernen zweier surjektiver Abbildungen. -/
noncomputable def quotientEquiv {d : ℕ} {G H : Type} [Group G] [Group H]
    {π : G →* Multiplicative (Vec d)} {ρ : H →* Multiplicative (Vec d)}
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ) (g : BasisChange d) :
    (G ⧸ π.ker) ≃* (H ⧸ ρ.ker) :=
  ((QuotientGroup.quotientKerEquivOfSurjective π hπ).trans (basisMul g)).trans
    (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).symm

/-- Die Klasse von `x` geht genau dann auf die Klasse von `y`, wenn der
Basiswechsel das Bild von `x` auf das Bild von `y` abbildet. -/
theorem quotientEquiv_mk_iff {d : ℕ} {G H : Type} [Group G] [Group H]
    {π : G →* Multiplicative (Vec d)} {ρ : H →* Multiplicative (Vec d)}
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ) (g : BasisChange d)
    (x : G) (y : H) :
    quotientEquiv hπ hρ g (QuotientGroup.mk' π.ker x) = QuotientGroup.mk' ρ.ker y ↔
      g (π x).toAdd = (ρ y).toAdd := by
  have e1 : QuotientGroup.quotientKerEquivOfSurjective π hπ
      (QuotientGroup.mk' π.ker x) = π x := rfl
  have e2 : QuotientGroup.quotientKerEquivOfSurjective ρ hρ
      (QuotientGroup.mk' ρ.ker y) = ρ y := rfl
  have h1 : QuotientGroup.quotientKerEquivOfSurjective ρ hρ
      (quotientEquiv hπ hρ g (QuotientGroup.mk' π.ker x)) = basisMul g (π x) := by
    have h := (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).apply_symm_apply
      (basisMul g (QuotientGroup.quotientKerEquivOfSurjective π hπ
        (QuotientGroup.mk' π.ker x)))
    exact h.trans (congrArg (fun z => basisMul g z) e1)
  constructor
  · intro h
    have h' := congrArg
      (fun z => QuotientGroup.quotientKerEquivOfSurjective ρ hρ z) h
    have h3 : basisMul g (π x) = ρ y := h1.symm.trans (h'.trans e2)
    have h4 := congrArg (fun z => Multiplicative.toAdd z) h3
    exact h4
  · intro h
    have h3 : basisMul g (π x) = ρ y := by
      have h4 := congrArg (fun v => Multiplicative.ofAdd v) h
      exact h4
    apply (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).injective
    exact h1.trans (h3.trans e2.symm)

/-! ### Folgerungen aus den Markierungsdaten -/

section Data

variable {d h : ℕ} {G : Type} [Group G] {p : Marked d} {t : G}
  {π : G →* Multiplicative (Vec d)}

/-- Der ausgezeichnete Erzeuger liegt im Kern. -/
theorem gen_mem_ker (hp : HasMarked p h t π) : t ∈ π.ker := by
  rw [hp.ker]
  exact Subgroup.mem_zpowers t

/-- Der ausgezeichnete Erzeuger wird auf das neutrale Element abgebildet. -/
theorem map_gen (hp : HasMarked p h t π) : π t = 1 :=
  MonoidHom.mem_ker.mp (gen_mem_ker hp)

/-- Der Kern ist zentral. -/
theorem ker_le_center (hp : HasMarked p h t π) : π.ker ≤ Subgroup.center G := by
  rw [hp.ker]
  exact Subgroup.zpowers_le.mpr hp.central

/-- Alle Quadrate liegen im Kern. -/
theorem square_mem_ker (hp : HasMarked p h t π) (x : G) : x ^ 2 ∈ π.ker := by
  obtain ⟨i, hi⟩ := hp.squares x
  rw [hi]
  exact Subgroup.pow_mem _ (gen_mem_ker hp) _

/-- Der Kommutator als einzelne Potenz des Erzeugers. -/
theorem bracket_eq_pow (hp : HasMarked p h t π) (x y : G) :
    ⁅x, y⁆ = t ^ (2 ^ (h - 1) * (p.b (π x).toAdd (π y).toAdd).val) :=
  (hp.bracket x y).trans (pow_mul t _ _).symm

end Data

/-- Multiplikation mit einer passenden Potenz des zentralen Elements `s`
ändert den geraden Anteil im Exponenten des Quadrats beliebig ab. -/
theorem square_adjust {H : Type*} [Group H] {s y : H}
    (hs : s ∈ Subgroup.center H) {i j r : ℕ} (hy : y ^ 2 = s ^ (2 * j + r)) :
    (y * s ^ ((i : ℤ) - (j : ℤ))) ^ 2 = s ^ (2 * i + r) := by
  have hys : Commute y s := Subgroup.mem_center_iff.mp hs y
  have hc : Commute y (s ^ ((i : ℤ) - (j : ℤ))) := hys.zpow_right _
  have e : ((2 * j + r : ℕ) : ℤ) + (((i : ℤ) - (j : ℤ)) + ((i : ℤ) - (j : ℤ))) =
      ((2 * i + r : ℕ) : ℤ) := by
    omega
  rw [hc.mul_pow, hy, pow_two (s ^ ((i : ℤ) - (j : ℤ))),
    ← zpow_natCast s (2 * j + r), ← zpow_natCast s (2 * i + r),
    ← zpow_add, ← zpow_add, e]

/-! ### Der Hebungssatz -/

/-- Allgemeine Fassung: Weder Endlichkeit noch eine Schranke an `h`
wird benötigt. -/
theorem exists_equiv_of_marked {d h : ℕ} {G H : Type} [Group G] [Group H]
    {p q : Marked d} {t : G} {s : H}
    {π : G →* Multiplicative (Vec d)} {ρ : H →* Multiplicative (Vec d)}
    (hp : HasMarked p h t π) (hq : HasMarked q h s ρ) (g : BasisChange d)
    (hl : ∀ x, p.l x = q.l (g x)) (hb : ∀ x y, p.b x y = q.b (g x) (g y)) :
    ∃ e : G ≃* H, e t = s ∧ ∀ x, (ρ (e x)).toAdd = g (π x).toAdd := by
  have sqG : ∀ x : G, x ^ 2 ∈ π.ker := square_mem_ker hp
  have sqH : ∀ y : H, y ^ 2 ∈ ρ.ker := square_mem_ker hq
  obtain ⟨a, ha⟩ := exists_cyclic_equiv hp.ker hq.ker (hp.order.trans hq.order.symm)
  -- Fassung der Kernabbildung für natürliche Exponenten
  have haN : ∀ (m : ℕ) (k : π.ker), (k : G) = t ^ m → (a k : H) = s ^ m := by
    intro m k hk
    exact (ha (m : ℤ) k (hk.trans (zpow_natCast t m).symm)).trans (zpow_natCast s m)
  -- Zu jedem Element gibt es ein Gegenstück mit passendem Quadrat
  have hsq : ∀ x : G, ∃ y : H,
      quotientEquiv hp.onto hq.onto g (QuotientGroup.mk' π.ker x) =
        QuotientGroup.mk' ρ.ker y ∧
      a ⟨x ^ 2, sqG x⟩ = ⟨y ^ 2, sqH y⟩ := by
    intro x
    obtain ⟨y, hy⟩ := hq.onto (Multiplicative.ofAdd (g (π x).toAdd))
    have hy' : g (π x).toAdd = (ρ y).toAdd := by
      have h1 := congrArg (fun z => Multiplicative.toAdd z) hy
      exact h1.symm
    obtain ⟨i, hi⟩ := hp.squares x
    obtain ⟨j, hj⟩ := hq.squares y
    have hr : (q.l (ρ y).toAdd).val = (p.l (π x).toAdd).val := by
      rw [hl, hy']
    rw [hr] at hj
    refine ⟨y * s ^ ((i : ℤ) - (j : ℤ)), ?_, ?_⟩
    · apply (quotientEquiv_mk_iff hp.onto hq.onto g _ _).mpr
      have hs1 : ρ (s ^ ((i : ℤ) - (j : ℤ))) = 1 := by
        rw [map_zpow, map_gen hq, one_zpow]
      have hz : ρ (y * s ^ ((i : ℤ) - (j : ℤ))) = ρ y := by
        rw [map_mul, hs1, mul_one]
      rw [hz]
      exact hy'
    · apply Subtype.ext
      exact (haN _ ⟨x ^ 2, sqG x⟩ hi).trans (square_adjust hq.central hj).symm
  have hlift : ∃ e : G ≃* H, (∀ k : π.ker, e (k : G) = (a k : H)) ∧
      ∀ x : G, quotientEquiv hp.onto hq.onto g (QuotientGroup.mk' π.ker x) =
        QuotientGroup.mk' ρ.ker (e x) := by
    refine CyclicLift.exists_lift (ker_le_center hp) (ker_le_center hq) a
      (quotientEquiv hp.onto hq.onto g) sqG sqH hsq ?_
    -- Die Kommutatoren hängen nur von den Klassen ab
    intro x x' y y' hxy hxy'
    have h1 := (quotientEquiv_mk_iff hp.onto hq.onto g x y).mp hxy
    have h2 := (quotientEquiv_mk_iff hp.onto hq.onto g x' y').mp hxy'
    have hv : (q.b (ρ y).toAdd (ρ y').toAdd).val =
        (p.b (π x).toAdd (π x').toAdd).val := by
      rw [hb, h1, h2]
    have hG := bracket_eq_pow hp x x'
    have hH := bracket_eq_pow hq y y'
    rw [hv] at hH
    have hm : ⁅x, x'⁆ ∈ π.ker := by
      rw [hG]
      exact Subgroup.pow_mem _ (gen_mem_ker hp) _
    apply Subtype.ext
    exact (haN _ ⟨⁅x, x'⁆, hm⟩ hG).trans hH.symm
  obtain ⟨e, heK, heQ⟩ := hlift
  refine ⟨e, ?_, fun x =>
    ((quotientEquiv_mk_iff hp.onto hq.onto g x (e x)).mp (heQ x)).symm⟩
  have h1 := heK ⟨t, gen_mem_ker hp⟩
  have h2 := haN 1 ⟨t, gen_mem_ker hp⟩ (pow_one t).symm
  exact h1.trans (h2.trans (pow_one s))

/-- Hebungssatz für endliche Gruppen: Ein Basiswechsel, der die Markierungen
ineinander überführt, stammt von einem Isomorphismus, der die
ausgezeichneten Erzeuger aufeinander abbildet. -/
theorem exists_marked_lift {d h : ℕ} {G H : Type} [Group G] [Group H]
    [Finite G] [Finite H] {p q : Marked d} {t : G} {s : H}
    {π : G →* Multiplicative (Vec d)} {ρ : H →* Multiplicative (Vec d)}
    (_hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ)
    (g : BasisChange d)
    (hl : ∀ x, p.l x = q.l (g x)) (hb : ∀ x y, p.b x y = q.b (g x) (g y)) :
    ∃ e : G ≃* H, e t = s ∧ ∀ x, (ρ (e x)).toAdd = g (π x).toAdd :=
  exists_equiv_of_marked hp hq g hl hb

end Gruppen2048.MarkedLift
