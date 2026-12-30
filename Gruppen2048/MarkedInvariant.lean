module

public import Gruppen2048.Marked
public import Gruppen2048.MarkedExtract

/-!
# Invarianz der markierten Daten unter Isomorphismen

Es seien G und H zentrale Erweiterungen mit markierten Daten p und q.
Ein Isomorphismus e von G nach H, der den Kern von π auf den Kern von ρ
abbildet, induziert einen Basiswechsel g des Quotienten, der die
Linearform und die Paarung von p in die von q überführt. Außerdem
bildet e die ausgezeichnete zentrale Involution auf die von H ab.

Die Endlichkeit von G und H wird nirgends benötigt, denn die Ordnungen
von t und s sind Teil der Daten. Die Sätze gelten daher insbesondere
für endliche Gruppen.
-/

@[expose] public section

namespace Gruppen2048.MarkedInvariant

open Gruppen2048.Binary
open Gruppen2048.MarkedExtract (bit_cases vec_add_self natCast_val_bit val_one_bit
  natCast_two_mul natCast_bit_eq_of_pow_eq exists_nat_pow)
open scoped commutatorElement

/-! ### Hilfssätze über Zweierpotenzen und Bits -/

theorem two_pow_split {h : ℕ} (hh : 1 ≤ h) : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, Nat.mul_comm]

/-- Hat t die Ordnung 2^h mit h ≥ 1, so ist t^(2^(h-1)) nicht trivial. -/
theorem involution_ne_one {G : Type*} [Group G] {t : G} {h : ℕ} (hh : 1 ≤ h)
    (ho : orderOf t = 2 ^ h) : t ^ (2 ^ (h - 1) : ℕ) ≠ 1 := by
  intro e
  have hpos : 0 < (2 : ℕ) ^ (h - 1) := Nat.two_pow_pos (h - 1)
  have hd : orderOf t ∣ 2 ^ (h - 1) := orderOf_dvd_of_pow_eq_one e
  have hle : orderOf t ≤ 2 ^ (h - 1) := Nat.le_of_dvd hpos hd
  rw [ho, two_pow_split hh] at hle
  omega

/-- Ein Bit ist durch die zugehörige Potenz eines nichttrivialen Elements bestimmt. -/
theorem bit_eq_of_pow_eq {G : Type*} [Group G] {z : G} (hz : z ≠ 1) {a b : F}
    (e : z ^ a.val = z ^ b.val) : a = b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  · rfl
  · rw [ZMod.val_zero, val_one_bit, pow_zero, pow_one] at e
    exact absurd e.symm hz
  · rw [ZMod.val_zero, val_one_bit, pow_zero, pow_one] at e
    exact absurd e hz
  · rfl

theorem cast_bit (k : ℕ) (a : F) : ((2 * k + a.val : ℕ) : F) = a := by
  rw [Nat.cast_add, natCast_two_mul, natCast_val_bit, zero_add]

theorem cast_odd (m : ℕ) : ((2 * m + 1 : ℕ) : F) = 1 := by
  rw [Nat.cast_add, natCast_two_mul, zero_add, Nat.cast_one]

/-! ### Der induzierte Isomorphismus der Quotienten -/

variable {d h : ℕ} {G H : Type} [Group G] [Group H]
variable {p q : Marked d} {t : G} {s : H}
variable {π : G →* Multiplicative (Vec d)} {ρ : H →* Multiplicative (Vec d)}
variable {e : G ≃* H}

/-- Unter e entsprechen sich die Kerne elementweise. -/
theorem map_eq_one_iff_of_ker (hhker : π.ker.map e.toMonoidHom = ρ.ker) (x : G) :
    ρ (e x) = 1 ↔ π x = 1 := by
  constructor
  · intro hx
    have h1 : e x ∈ π.ker.map e.toMonoidHom := by
      rw [hhker]
      exact MonoidHom.mem_ker.2 hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h1
    have h2 : y = x := e.injective hyx
    rw [← h2]
    exact MonoidHom.mem_ker.1 hy
  · intro hx
    have h1 : e x ∈ π.ker.map e.toMonoidHom :=
      Subgroup.mem_map.2 ⟨x, MonoidHom.mem_ker.2 hx, rfl⟩
    rw [hhker] at h1
    exact MonoidHom.mem_ker.1 h1

/-- Zwei Elemente haben genau dann gleiches Bild unter ρ ∘ e, wenn sie
gleiches Bild unter π haben. -/
theorem image_eq_iff (hhker : π.ker.map e.toMonoidHom = ρ.ker) (x y : G) :
    ρ (e x) = ρ (e y) ↔ π x = π y := by
  have h1 := map_eq_one_iff_of_ker hhker (x * y⁻¹)
  simp only [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

/-- Jeder Vektor besitzt einen Lift nach G. -/
theorem exists_lift (hπ : Function.Surjective π) (v : Vec d) :
    ∃ x : G, (π x).toAdd = v := by
  obtain ⟨x, hx⟩ := hπ (Multiplicative.ofAdd v)
  exact ⟨x, by rw [hx, toAdd_ofAdd]⟩

/-- Der von e auf den Quotienten induzierte Basiswechsel. -/
theorem exists_basisChange (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    ∃ g : BasisChange d, ∀ x : G, (ρ (e x)).toAdd = g (π x).toAdd := by
  -- Wahl beliebiger Lifts; das Ergebnis hängt nicht von ihnen ab.
  have hlift : ∀ v : Vec d, ∃ x : G, (π x).toAdd = v := exists_lift hπ
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec d → Vec d, ∀ x : G, φ (π x).toAdd = (ρ (e x)).toAdd := by
    choose u hu using hlift
    refine ⟨fun v => (ρ (e (u v))).toAdd, fun x => ?_⟩
    have h1 : π (u (π x).toAdd) = π x := Multiplicative.toAdd.injective (hu (π x).toAdd)
    have h2 : ρ (e (u (π x).toAdd)) = ρ (e x) := (image_eq_iff hhker _ x).2 h1
    show (ρ (e (u (π x).toAdd))).toAdd = (ρ (e x)).toAdd
    rw [h2]
  -- Additivität
  have hadd : ∀ v w : Vec d, φ (v + w) = φ v + φ w := by
    intro v w
    obtain ⟨x, rfl⟩ := hlift v
    obtain ⟨y, rfl⟩ := hlift w
    have h1 := hφ (x * y)
    simp only [map_mul, toAdd_mul] at h1
    rw [hφ x, hφ y]
    exact h1
  have h0 : φ 0 = 0 := by
    have h1 := hadd 0 0
    rw [add_zero, vec_add_self] at h1
    exact h1
  -- Über F folgt die Linearität aus der Additivität.
  have hsmul : ∀ (c : F) (v : Vec d), φ (c • v) = c • φ v := by
    intro c v
    rcases bit_cases c with rfl | rfl
    · rw [zero_smul, zero_smul, h0]
    · rw [one_smul, one_smul]
  have hinj : ∀ v w : Vec d, φ v = φ w → v = w := by
    intro v w hvw
    obtain ⟨x, rfl⟩ := hlift v
    obtain ⟨y, rfl⟩ := hlift w
    rw [hφ x, hφ y] at hvw
    have h1 : ρ (e x) = ρ (e y) := Multiplicative.toAdd.injective hvw
    rw [(image_eq_iff hhker x y).1 h1]
  have hsurj : ∀ w : Vec d, ∃ v : Vec d, φ v = w := by
    intro w
    obtain ⟨y, hy⟩ := hρ (Multiplicative.ofAdd w)
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨(π x).toAdd, by rw [hφ x, hy, toAdd_ofAdd]⟩
  choose ψ hψ using hsurj
  let g : Vec d ≃ₗ[F] Vec d :=
    { toFun := φ
      map_add' := hadd
      map_smul' := fun c v => hsmul c v
      invFun := ψ
      left_inv := fun v => hinj _ _ (hψ (φ v))
      right_inv := fun w => hψ w }
  exact ⟨g, fun x => (hφ x).symm⟩

/-! ### Das Bild des Erzeugers und der Involution -/

/-- Das Bild von t ist eine ungerade Potenz von s. -/
theorem exists_odd_pow (hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ)
    (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    ∃ m : ℕ, e t = s ^ (2 * m + 1) := by
  have hh1 : 1 ≤ h := by omega
  have hs : s ^ (2 ^ h : ℕ) = 1 := by
    rw [← hq.order]
    exact pow_orderOf_eq_one s
  have htk : π t = 1 := by
    have h1 : t ∈ π.ker := by
      rw [hp.ker]
      exact Subgroup.mem_zpowers t
    exact MonoidHom.mem_ker.1 h1
  have hek : e t ∈ Subgroup.zpowers s := by
    rw [← hq.ker]
    exact MonoidHom.mem_ker.2 ((map_eq_one_iff_of_ker hhker t).2 htk)
  obtain ⟨r, hr⟩ := exists_nat_pow (N := 2 ^ h) (Nat.two_pow_pos h) hs hek
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = 2 * m ∨ r = 2 * m + 1 := ⟨r / 2, by omega⟩
  rcases hm with hm | hm
  · -- Ein gerader Exponent würde die Ordnung von t verkleinern.
    exfalso
    have h1 : 2 * m * 2 ^ (h - 1) = 2 ^ h * m := by
      rw [two_pow_split hh1]
      exact Nat.mul_right_comm 2 m (2 ^ (h - 1))
    refine involution_ne_one hh1 hp.order (e.injective ?_)
    rw [map_pow, hr, hm, map_one, ← pow_mul, h1, pow_mul, hs, one_pow]
  · exact ⟨m, by rw [hr, hm]⟩

/-- Der Isomorphismus bildet die ausgezeichnete Involution von G auf die von H ab. -/
theorem map_involution (hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ)
    (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    e (t ^ (2 ^ (h - 1) : ℕ)) = s ^ (2 ^ (h - 1) : ℕ) := by
  have hh1 : 1 ≤ h := by omega
  obtain ⟨m, hm⟩ := exists_odd_pow hh hp hq hhker
  have hs : s ^ (2 ^ h : ℕ) = 1 := by
    rw [← hq.order]
    exact pow_orderOf_eq_one s
  have h1 : (2 * m + 1) * 2 ^ (h - 1) = 2 ^ h * m + 2 ^ (h - 1) := by
    rw [two_pow_split hh1, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
  rw [map_pow, hm, ← pow_mul, h1, pow_add, pow_mul, hs, one_pow, one_mul]

/-! ### Verträglichkeit mit Linearform und Paarung -/

/-- Die Parität der Quadratexponenten bleibt unter e erhalten. -/
theorem linear_eq (hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ)
    (hhker : π.ker.map e.toMonoidHom = ρ.ker) (x : G) :
    p.l (π x).toAdd = q.l (ρ (e x)).toAdd := by
  have hh1 : 1 ≤ h := by omega
  obtain ⟨m, hm⟩ := exists_odd_pow hh hp hq hhker
  obtain ⟨i, hi⟩ := hp.squares x
  obtain ⟨j, hj⟩ := hq.squares (e x)
  have h1 : e (x ^ 2) = e (t ^ (2 * i + (p.l (π x).toAdd).val)) := by rw [hi]
  rw [map_pow, map_pow, hm, hj, ← pow_mul] at h1
  have h2 := natCast_bit_eq_of_pow_eq hh1 hq.order h1
  rw [cast_bit j, Nat.cast_mul, cast_odd m, cast_bit i, one_mul] at h2
  exact h2.symm

/-- Die Kommutatorpaarung bleibt unter e erhalten. -/
theorem bracket_eq (hh : 2 ≤ h) (hp : HasMarked p h t π) (hq : HasMarked q h s ρ)
    (hhker : π.ker.map e.toMonoidHom = ρ.ker) (x y : G) :
    p.b (π x).toAdd (π y).toAdd = q.b (ρ (e x)).toAdd (ρ (e y)).toAdd := by
  have hh1 : 1 ≤ h := by omega
  have h1 : e ⁅x, y⁆ = ⁅e x, e y⁆ := by
    simp only [commutatorElement_def, map_mul, map_inv]
  rw [hp.bracket x y, map_pow, map_involution hh hp hq hhker,
    hq.bracket (e x) (e y)] at h1
  exact bit_eq_of_pow_eq (involution_ne_one hh1 hq.order) h1

/-! ### Hauptsatz -/

/-- Ein mit den Kernen verträglicher Isomorphismus induziert einen Basiswechsel,
der die markierten Daten ineinander überführt. -/
theorem exists_basisChange_of_mulEquiv (hh : 2 ≤ h) (hp : HasMarked p h t π)
    (hq : HasMarked q h s ρ) (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    ∃ g : BasisChange d, (∀ x, (ρ (e x)).toAdd = g (π x).toAdd) ∧
      (∀ x, p.l x = q.l (g x)) ∧ ∀ x y, p.b x y = q.b (g x) (g y) := by
  obtain ⟨g, hg⟩ := exists_basisChange hp.onto hq.onto hhker
  refine ⟨g, hg, ?_, ?_⟩
  · intro v
    obtain ⟨x, rfl⟩ := exists_lift hp.onto v
    rw [← hg x]
    exact linear_eq hh hp hq hhker x
  · intro v w
    obtain ⟨x, rfl⟩ := exists_lift hp.onto v
    obtain ⟨y, rfl⟩ := exists_lift hp.onto w
    rw [← hg x, ← hg y]
    exact bracket_eq hh hp hq hhker x y

/-- Die markierten Daten sind äquivalent. -/
theorem markedRel_of_mulEquiv (hh : 2 ≤ h) (hp : HasMarked p h t π)
    (hq : HasMarked q h s ρ) (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    (markedRel d).r p q := by
  obtain ⟨g, _, hl, hb⟩ := exists_basisChange_of_mulEquiv hh hp hq hhker
  exact ⟨g, hl, hb⟩

/-- Der Typ der markierten Daten ist eine Invariante der Erweiterung. -/
theorem markedType_eq_of_mulEquiv (hh : 2 ≤ h) (hp : HasMarked p h t π)
    (hq : HasMarked q h s ρ) (hhker : π.ker.map e.toMonoidHom = ρ.ker) :
    Quotient.mk (markedRel d) p = Quotient.mk (markedRel d) q :=
  Quotient.sound (s := markedRel d) (markedRel_of_mulEquiv hh hp hq hhker)

end Gruppen2048.MarkedInvariant
