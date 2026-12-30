module

public import Gruppen2048.CyclicActionExtract

/-!
# Isomorphismen der nichtzentralen Modelle

Ein Gruppenisomorphismus erhält den Zentralisator des ersten Gliedes.
Seine Einschränkung identifiziert die beiden zentralen Gruppen. Das Bild
des weiteren Erzeugers hat die Form v y. Die Quadrate der zweiten
Nebenklasse liefern genau die affine Bedingung an die Daten.

Umgekehrt bestimmen diese Quadrate sowohl das Quadrat des zusätzlichen
Erzeugers als auch seine Konjugationswirkung. Damit lässt sich der
vorgegebene Isomorphismus der zentralen Gruppen fortsetzen.
-/

@[expose] public section

namespace Gruppen2048.CyclicAction

theorem map_H {G J : Type} [Group G] [Group J] (e : G ≃* J)
    {x : G} (hx : x ∈ H G) : e x ∈ H J := by
  rw [mem_H_iff, ← series_iso e]
  rintro _ ⟨u, hu, rfl⟩
  change e x * e u = e u * e x
  rw [← map_mul, ← map_mul, (mem_H_iff.mp hx u hu).eq]

end Gruppen2048.CyclicAction

namespace Gruppen2048.Binary.CyclicModel.Data

open Gruppen2048.CyclicAction

variable {D E : Type} [Group D] [Group E] {d h : ℕ} (r : Data D d h) (s : Data E d h)

theorem z_mem : r.z ∈ series D 1 := by
  rw [r.marked.series_eq]
  exact Subgroup.npow_mem_zpowers _ _

theorem z_involution [Finite D] : Involution r.z := by
  obtain ⟨z, hz⟩ := exists_involution r.marked.series_cyclic r.marked.series_order
    (by have := r.hh; omega)
  rw [(hz.classify _ r.z_mem r.z_sq).resolve_left r.z_ne]
  exact hz

/-- Jeder Isomorphismus der zentralen Gruppen identifiziert die beiden
eindeutigen Involutionen ihrer jeweiligen ersten Glieder. -/
theorem map_z [Finite E] (i : D ≃* E) : i r.z = s.z := by
  have hm : i r.z ∈ series E 1 := by
    rw [← series_iso i]
    exact ⟨r.z, r.z_mem, rfl⟩
  have hs : (i r.z) ^ 2 = 1 := by rw [← map_pow, r.z_sq, map_one]
  exact (s.z_involution.classify _ hm hs).resolve_left
    (fun he => r.z_ne (i.map_eq_one_iff.mp he))

theorem value_one : r.value 1 = 0 := by
  rw [value, map_one]
  exact r.q.property.1

theorem image_incl (e : r.Carrier ≃* s.Carrier) (x : D) : e (r.incl x) ∈ s.incl.range := by
  rw [← s.centralizer_eq]
  exact map_H e (r.incl_mem_H x)

theorem restrict (e : r.Carrier ≃* s.Carrier) :
    ∃ i : D ≃* E, ∀ x : D, s.incl (i x) = e (r.incl x) := by
  choose i hi using fun x => MonoidHom.mem_range.mp (r.image_incl s e x)
  have hinj : Function.Injective i := by
    intro x y he
    apply r.inj
    apply e.injective
    rw [← hi, ← hi, he]
  have hsurj : Function.Surjective i := by
    intro y
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (s.image_incl r e.symm y)
    refine ⟨x, s.inj ?_⟩
    rw [hi, hx, e.apply_symm_apply]
  have hmul (x y : D) : i (x*y) = i x * i y := by
    apply s.inj
    rw [hi, map_mul, map_mul, map_mul, hi, hi]
  let f : D →* E := MonoidHom.mk' i hmul
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, hi⟩

theorem image_y (e : r.Carrier ≃* s.Carrier) :
    ∃ v : E, e r.y = s.incl v * s.y := by
  obtain ⟨v, hv | hv⟩ := s.cases_word (e r.y)
  · have hm := s.image_incl r e.symm v
    rw [← hv, e.symm_apply_apply] at hm
    exact (r.y_outside hm).elim
  · exact ⟨v, hv⟩

theorem affine_of_equiv [Finite E] (e : r.Carrier ≃* s.Carrier) :
    ∃ (i : D ≃* E) (v : E), i r.z = s.z ∧
      ∀ x : D, r.value x + r.eps = s.value (i x * v) + s.eps := by
  obtain ⟨i, hi⟩ := r.restrict s e
  obtain ⟨v, hv⟩ := r.image_y s e
  have hz := r.map_z s i
  refine ⟨i, v, hz, fun x => ?_⟩
  have he := congrArg e (r.square_word x)
  rw [map_pow, map_mul, hv, ← hi, ← mul_assoc, ← map_mul, s.square_word, ← hi, map_pow i, hz] at he
  have hf := congrArg bit (s.inj he)
  rw [s.z_involution.bit_pow, s.z_involution.bit_pow] at hf
  exact hf.symm

theorem equiv_of_affine [Finite E] (i : D ≃* E) (v : E) (hz : i r.z = s.z)
    (hf : ∀ x : D, r.value x + r.eps = s.value (i x * v) + s.eps) :
    ∃ e : r.Carrier ≃* s.Carrier, (∀ x, e (r.incl x) = s.incl (i x)) ∧
      e r.y = s.incl v * s.y := by
  let j := s.incl.comp i.toMonoidHom
  let a := s.incl v * s.y
  have hu (x : D) : (j x * a) ^ 2 = j (r.z ^ (r.value x + r.eps).val) := by
    change (s.incl (i x) * (s.incl v * s.y)) ^ 2 = s.incl (i (r.z ^ _))
    rw [← mul_assoc, ← map_mul, s.square_word, map_pow i, hz, hf]
  have hs : a ^ 2 = j (r.z ^ r.eps.val) := by
    have hh := hu 1
    rw [map_one j, one_mul, r.value_one, zero_add] at hh
    exact hh
  have hconj (x : D) : MulAut.conj a (j x) = j (x⁻¹ * r.z ^ (r.value x).val) := by
    have he := hu x
    rw [square_shift, delta, hs, r.z_pow_add, map_mul j] at he
    rw [map_mul j, map_inv j, eq_inv_mul_iff_mul_eq]
    exact mul_right_cancel he
  have hout : a ∉ j.range := by
    rintro ⟨x, hx⟩
    apply s.y_outside
    refine ⟨v⁻¹ * i x, ?_⟩
    change s.incl (i x) = s.incl v * s.y at hx
    rw [map_mul, map_inv, hx, inv_mul_cancel_left]
  have hcard : Nat.card s.Carrier = Nat.card D * 2 := by rw [s.card, Nat.card_congr i.toEquiv]
  obtain ⟨e, he, _⟩ := r.universal j a hcard (s.inj.comp i.injective) hout hs hconj
  exact ⟨e, he⟩

theorem equiv_iff [Finite E] :
    Nonempty (r.Carrier ≃* s.Carrier) ↔ ∃ (i : D ≃* E) (v : E), i r.z = s.z ∧
      ∀ x : D, r.value x + r.eps = s.value (i x * v) + s.eps := by
  constructor
  · rintro ⟨e⟩
    exact r.affine_of_equiv s e
  · rintro ⟨i, v, hz, hf⟩
    obtain ⟨e, _⟩ := r.equiv_of_affine s i v hz hf
    exact ⟨e⟩

end Gruppen2048.Binary.CyclicModel.Data
