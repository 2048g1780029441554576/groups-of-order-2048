module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Isomorphismen zentraler Erweiterungen

Die Wahl eines Vertreters jeder Nebenklasse liefert Koordinaten auf der
Gruppe. Der Faktor beschreibt das Produkt der Vertreter. Ein Wechsel der
Vertreter bewirkt genau den Korrekturterm in `extension_iso_iff`.
-/

@[expose] public section

namespace Gruppen2048
noncomputable section

open QuotientGroup (mk')

variable {G H : Type} [Group G] [Group H]

section Coordinates

variable (K : Subgroup G) [K.Normal]

/-- Ein fest gewählter Vertreter jeder Nebenklasse. -/
def representative (x : G ⧸ K) : G := Quotient.out x

theorem mk_representative (x : G ⧸ K) : mk' K (representative K x) = x :=
  QuotientGroup.out_eq' x

def coordinate (g : G) : K :=
  ⟨g / representative K (mk' K g), by
    apply (QuotientGroup.eq_one_iff _).mp
    change mk' K (g / representative K (mk' K g)) = 1
    rw [map_div, mk_representative, div_self']⟩

private def assemble (k : K) (x : G ⧸ K) : G := k * representative K x

private theorem mk_assemble (k : K) (x : G ⧸ K) : mk' K (assemble K k x) = x := by
  have hk : mk' K k = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
  rw [assemble, map_mul, mk_representative, hk, one_mul]

private theorem assemble_coordinate (g : G) :
    assemble K (coordinate K g) (mk' K g) = g :=
  div_mul_cancel _ _

private def coordinates : K × (G ⧸ K) ≃ G where
  toFun p := assemble K p.1 p.2
  invFun g := (coordinate K g, mk' K g)
  left_inv := by
    rintro ⟨k, x⟩
    refine Prod.ext (Subtype.ext ?_) (mk_assemble K k x)
    change assemble K k x / representative K (mk' K (assemble K k x)) = (k : G)
    rw [mk_assemble, assemble, mul_div_cancel_right]
  right_inv := assemble_coordinate K

/-- Der Faktor der gewählten Transversale, mit Werten in der Untergruppe. -/
def factor (x y : G ⧸ K) : K :=
  coordinate K (representative K x * representative K y)

theorem representative_mul (x y : G ⧸ K) :
    representative K x * representative K y =
      (factor K x y : G) * representative K (x * y) := by
  have h := (assemble_coordinate K (representative K x * representative K y)).symm
  rw [map_mul, mk_representative, mk_representative] at h
  exact h

/-- Die Assoziativität des Produkts dreier Vertreter liefert die Kozykelgleichung. -/
theorem factor_cocycle (hK : K ≤ Subgroup.center G) (x y z : G ⧸ K) :
    factor K x y * factor K (x * y) z = factor K y z * factor K x (y * z) := by
  have hc := Subgroup.mem_center_iff.mp (hK (factor K y z).property) (representative K x)
  have ha := mul_assoc (representative K x) (representative K y) (representative K z)
  rw [representative_mul K x y, representative_mul K y z,
    mul_assoc (factor K x y : G), representative_mul K (x * y) z,
    ← mul_assoc (representative K x), hc, mul_assoc (factor K y z : G),
    representative_mul K x (y * z), mul_assoc x] at ha
  apply Subtype.ext
  apply mul_right_cancel (b := representative K (x * (y * z)))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, mul_assoc (factor K y z : G)]
  exact ha

private theorem assemble_mul (hK : K ≤ Subgroup.center G) (k l : K) (x y : G ⧸ K) :
    assemble K k x * assemble K l y = assemble K (k * l * factor K x y) (x * y) := by
  have hl := Subgroup.mem_center_iff.mp (hK l.property) (representative K x)
  unfold assemble
  rw [mul_assoc, ← mul_assoc (representative K x), hl, mul_assoc (l : G), representative_mul]
  simp only [Subgroup.coe_mul, mul_assoc]

end Coordinates

variable {K : Subgroup G} {L : Subgroup H} [K.Normal] [L.Normal]

private def coordinateChange (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (u : (G ⧸ K) → L) :
    K × (G ⧸ K) ≃ L × (H ⧸ L) where
  toFun p := (a p.1 * u p.2, b p.2)
  invFun q := (a.symm (q.1 / u (b.symm q.2)), b.symm q.2)
  left_inv := by rintro ⟨k, x⟩; simp
  right_inv := by rintro ⟨l, y⟩; simp

/-- Ein Isomorphismus der Erweiterungen induziert Isomorphismen der Kerne
und der Quotienten. Die Bilder der Vertreter bestimmen die Korrektur. -/
private theorem factor_of_extension_iso (hL : L ≤ Subgroup.center H)
    (e : G ≃* H) (he : K.map e.toMonoidHom = L) :
    ∃ (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (u : (G ⧸ K) → L),
      ∀ x y, a (factor K x y) * u (x * y) = u x * u y * factor L (b x) (b y) := by
  let a := (e.subgroupMap K).trans (MulEquiv.subgroupCongr he)
  let b := QuotientGroup.congr K L e he
  let u := fun x => coordinate L (e (representative K x))
  have hb (x : G ⧸ K) : mk' L (e (representative K x)) = b x := by
    calc
      _ = b (mk' K (representative K x)) :=
        (QuotientGroup.congr_mk K L e he (representative K x)).symm
      _ = b x := by rw [mk_representative]
  have hu (x : G ⧸ K) : e (representative K x) = assemble L (u x) (b x) := by
    rw [← hb]
    exact (assemble_coordinate L _).symm
  refine ⟨a, b, u, ?_⟩
  intro x y
  have hm := map_mul e (representative K x) (representative K y)
  rw [representative_mul, map_mul, hu, hu, hu, assemble_mul L hL, ← map_mul b] at hm
  apply Subtype.ext
  apply mul_right_cancel (b := representative L (b (x * y)))
  rw [Subgroup.coe_mul L (a _) (u _), mul_assoc]
  exact hm

/-- Die Abbildung in Koordinaten ist bijektiv. Die Faktorbedingung sichert
die Verträglichkeit mit der Multiplikation. -/
private theorem extension_iso_of_factor (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H)
    (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (u : (G ⧸ K) → L)
    (hu : ∀ x y, a (factor K x y) * u (x * y) = u x * u y * factor L (b x) (b y)) :
    ∃ e : G ≃* H, K.map e.toMonoidHom = L := by
  let f := (coordinates K).symm.trans ((coordinateChange a b u).trans (coordinates L))
  have hf (k : K) (x : G ⧸ K) :
      f (assemble K k x) = assemble L (a k * u x) (b x) := by
    change coordinates L (coordinateChange a b u
      ((coordinates K).symm (coordinates K (k, x)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hm (g g' : G) : f (g * g') = f g * f g' := by
    obtain ⟨⟨k, x⟩, rfl⟩ := (coordinates K).surjective g
    obtain ⟨⟨l, y⟩, rfl⟩ := (coordinates K).surjective g'
    change f (assemble K k x * assemble K l y) = f (assemble K k x) * f (assemble K l y)
    rw [assemble_mul K hK, hf, hf, hf, assemble_mul L hL, map_mul b]
    have hc : u x * a l = a l * u x :=
      Subtype.ext (Subgroup.mem_center_iff.mp (hL (a l).property) (u x))
    rw [map_mul a, map_mul a, mul_assoc (a k * a l), hu,
      ← mul_assoc (a k * u x), mul_assoc (a k) (u x) (a l), hc]
    simp only [mul_assoc]
  let e : G ≃* H := { f with map_mul' := hm }
  have hb (g : G) : mk' L (e g) = b (mk' K g) := by
    obtain ⟨⟨k, x⟩, rfl⟩ := (coordinates K).surjective g
    change mk' L (f (assemble K k x)) = b (mk' K (assemble K k x))
    rw [hf, mk_assemble, mk_assemble]
  refine ⟨e, Subgroup.ext ?_⟩
  intro y
  rw [Subgroup.mem_map_equiv, ← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff]
  change mk' K (e.symm y) = 1 ↔ mk' L y = 1
  have h := hb (e.symm y)
  rw [e.apply_symm_apply] at h
  rw [h, b.map_eq_one_iff]

/-- Zwei zentrale Erweiterungen sind genau dann isomorph, wenn Isomorphismen
auf den Kernen und Quotienten ihre Faktoren bis auf einen Wechsel der
Nebenklassenvertreter ineinander überführen. -/
theorem extension_iso_iff (hK : K ≤ Subgroup.center G) (hL : L ≤ Subgroup.center H) :
    (∃ e : G ≃* H, K.map e.toMonoidHom = L) ↔
      ∃ (a : K ≃* L) (b : (G ⧸ K) ≃* (H ⧸ L)) (u : (G ⧸ K) → L),
        ∀ x y, a (factor K x y) * u (x * y) = u x * u y * factor L (b x) (b y) := by
  constructor
  · rintro ⟨e, he⟩
    exact factor_of_extension_iso hL e he
  · rintro ⟨a, b, u, hu⟩
    exact extension_iso_of_factor hK hL a b u hu

end
end Gruppen2048
