module

public import Gruppen2048.PcSpaceFamily

/-! Vier zertifizierte Summen bestimmen die Anzahl der zulässigen Bahnen. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e n a b c f : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

theorem FamilyCert.count (h : FamilyCert e n ms gens route) (ht : totals e ms a b c f) :
    number (rightGroup (family (e+1) n ms)).subtype (ValidSpace 3) =
      countThree n a b c f := by
  let T := family (e+1) n ms
  let A := rightGroup T
  let ρ := A.subtype
  let : Nonempty (Fin n) := ⟨⟨0,h.pos⟩⟩
  let := finite_basis (e+1)
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨σ,hs⟩ := exists_short_action ρ h.fixes
  obtain ⟨t,he,hp⟩ := rightGroup_table T h.inj h.perm_all
  have full (i : Fin n) : Encodes (ρ (t i)) ms[i.val]! :=
    encodes_matrix (he i) (validLine_spec (h.line i)).1
  have short (i : Fin n) : Encodes (σ (t i)) (shorten ms[i.val]!) :=
    encodes_short (he i) (hs (t i)) (h.line i)
  have h3 : (∑ i, innerSum (ρ (t i)) 3) = a :=
    (sum_from_list _ (valueThree (e+1)) h.len (fun i => innerSum_3 (full i))).trans ht.1
  have h2 : (∑ i, innerSum (ρ (t i)) 2) = b :=
    (sum_from_list _ (valueTwo (e+1)) h.len (fun i => innerSum_2 (full i))).trans ht.2.1
  have hq2 : (∑ i, innerSum (σ (t i)) 2) = c :=
    (sum_from_list _ (fun cs => valueTwo e (shorten cs)) h.len
      (fun i => innerSum_2 (short i))).trans ht.2.2.1
  have hq1 : (∑ i, innerSum (σ (t i)) 1) = f :=
    (sum_from_list _ (fun cs => valueOne e (shorten cs)) h.len
      (fun i => innerSum_1 (short i))).trans ht.2.2.2
  change number ρ (ValidSpace 3) = _
  rw [number_congr ρ (P := ValidSpace 3) (R := fun U => rankOf U = 1+2 ∧ Disjoint (dropFirst e).ker U)
    (fun U => and_congr_right (fun _ => (dropFirst_disjoint U).symm))]
  rw [transverse ρ σ (dropFirst e) (dropFirst_surjective e) hs (dropFirst_rank e) 1]
  change allOrbits ρ 3 - allOrbits ρ 2 - (allOrbits σ 2 - allOrbits σ 1) = _
  rw [orbits_by_family ρ t hp 3, orbits_by_family ρ t hp 2, orbits_by_family σ t hp 2,
    orbits_by_family σ t hp 1,h3,h2,hq2,hq1,Fintype.card_fin,
    show frames 3 3 = 168 by decide +kernel, show frames 2 2 = 6 by decide +kernel,
    show frames 1 1 = 1 by decide +kernel,mul_one]
  rfl

end Gruppen2048.Binary.Space
