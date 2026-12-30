module

public import Gruppen2048.LayerOrbCover

/-! Nachweis eines Übergangs auf den unteren Schichten durch drei
Spaltenlisten. Nur q wird an allen Punkten geprüft, S und B auf Basen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing

variable {d e h k : ℕ}

theorem bitMap_eq {P : First d} {ps : List ℕ} (hp : Encodes P ps) (x : Vec d) :
    bitMap d ps x = P x := by
  obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective x
  exact (unpack_applyBits hp.1 i.val).symm.trans (hp.apply i.val)

abbrev Check (A B : Datum d e h) (q r : Vec d → Vec e) (ps qs zs : List ℕ) : Prop :=
  GoodMatrix d ps ∧ GoodMatrix e qs ∧ GoodMatrix h zs ∧
  (∀ (i : Fin (2^d)) j, bitMap e qs (q (unpack d i.val)) j =
    r (unpack d (applyBits ps i.val)) j) ∧
  (∀ (i : Fin e) j, bitMap h zs (A.S (unit i)) j = B.S (unpack e qs[i.val]!) j) ∧
  ∀ (i : Fin d) (l : Fin e) j, bitMap h zs (A.B (unit i) (unit l)) j =
    B.B (unpack d ps[i.val]!) (unpack e qs[l.val]!) j

theorem checked (A B : Datum d e h) {q r : Vec d → Vec e}
    (hq : ∀ x, quad A.s x = q x) (hr : ∀ x, quad B.s x = r x)
    {ps qs zs : List ℕ} (hc : Check A B q r ps qs zs) : ∃ g, A.Admits B g := by
  obtain ⟨hp,hm,hz,he,hs,hb⟩ := hc
  obtain ⟨P,hP⟩ := exists_basis hp
  obtain ⟨Q,hQ⟩ := exists_basis hm
  obtain ⟨Z,hZ⟩ := exists_basis hz
  refine ⟨(P,Q,Z),⟨?_,?_,?_⟩⟩
  · intro x
    obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective x
    change Q (quad A.s (unpack d i.val)) = quad B.s (P (unpack d i.val))
    rw [hq,hr,← bitMap_eq hQ,← hP.apply]
    exact funext (he i)
  · intro w
    change Z (A.S w) = B.S (Q w)
    rw [← vec_units w,map_sum,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,map_smul,map_smul,hQ.2.2,← bitMap_eq hZ,funext (hs i)]
  · intro x w
    change Z (A.B x w) = B.B (P x) (Q w)
    have hu (i : Fin d) : Z (A.B (unit i) w) = B.B (P (unit i)) (Q w) := by
      rw [← vec_units w,map_sum,map_sum,map_sum,map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul,map_smul,map_smul,map_smul,hQ.2.2,hP.2.2,← bitMap_eq hZ,funext (hb i l)]
    rw [← vec_units x,map_sum,LinearMap.sum_apply,map_sum,map_sum,map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,map_smul,LinearMap.smul_apply,hu]

#print axioms checked

end Gruppen2048.Binary.Fourth.Layer.Orb
