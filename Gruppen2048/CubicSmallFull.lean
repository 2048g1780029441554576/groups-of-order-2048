module

public import Gruppen2048.CubicSmallChunks
public import Gruppen2048.CubicSmallGrid4_3
public import Gruppen2048.ExactTwo

/-! The diagonal parent has the full general linear group as stabilizer.
Use the known fourteen classes directly. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Full

open Pairing Wide Wide.Three Support Grid4_3

def rows : List ℕ := [1,16,128,512]

theorem valid : GoodRows 4 10 rows := by decide +kernel

noncomputable abbrev target := family places_good4 valid

theorem member (P : First 4) : P ∈ parent target := by
  have he : ∀ i : Fin 16, evalWord 4 places4 rows i.val = i.val := by decide +kernel
  have hq : ∀ x, quad target x = x := by
    intro x
    obtain ⟨i,hi⟩ := (unpack_bijective 4).surjective x
    change unpack 4 i.val = x at hi
    rw [← hi,← evalWord_eq places_good4 (family_rows places_good4 valid) i.isLt,he i]
  exact (parent_iff target P).mpr ⟨P,fun x => by rw [hq,hq]⟩

noncomputable def lift : First 4 ≃ parent target :=
  ⟨fun P => ⟨P,member P⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

noncomputable def term (x : List ℕ) := parentScore 3 (lift (Binary.decode 4 x))

theorem diagonal : parentTotal target 3 =
    (List.zipWith (· * ·) (matrices4.map term) weights4).sum / 20160 := by
  let := finite_basis 4
  let := Fintype.ofFinite (First 4)
  let := Fintype.ofFinite (parent target)
  have hc : Nat.card (ParentMaps target target) = 20160 :=
    (Nat.card_congr lift).symm.trans ((basis_count 4).trans (by decide +kernel))
  have hconj : ∀ x y, IsConj x y → parentScore 3 (lift x) = parentScore 3 (lift y) := by
    intro x y h
    obtain ⟨T,rfl⟩ := isConj_iff.mp h
    exact parentScore_conj _ _ _ (isConj_iff.mpr ⟨lift T,Subtype.ext rfl⟩)
  rw [parentTotal,parentMass_scores,hc,← Equiv.sum_comp lift (parentScore 3),
    reps4.sum_eq _ hconj]
  simp only [representatives, List.zip, List.map_zipWith, List.zipWith_map_left,term,
    mul_comm]

def value (a : Ticket) := a.quick 4 4 3 10 places4 rows grid

theorem compute (a : Ticket) (ha : a.ready 4 4 4 10 places4 rows = true) :
    term a.move.pc = value a := by
  obtain ⟨P,hP,hval⟩ := a.value_eq places_good4 (family_rows places_good4 valid) ha full
  have hm : matOk 4 a.move.pc = true := by
    simp only [Ticket.ready,Bool.and_eq_true] at ha
    exact ha.1.1.1.1.2
  have he : lift (Binary.decode 4 a.move.pc) = P := Subtype.ext (encodes_eq (mat_ok hm) hP)
  rw [term,he,hval]
  simp only [value,Ticket.value,Ticket.quick,quick_eq (show 0 < 3*10 by decide)]

theorem result (ts : List Ticket) (hm : ts.map (fun x => x.move.pc) = matrices4)
    (ht : (ts.all fun x => x.ready 4 4 4 10 places4 rows) = true)
    {xs : List ℕ} (hx : ts.map value = xs)
    (hv : (List.zipWith (· * ·) xs weights4).sum / 20160 = 312) :
    Result places_good4 4 3 [rows] 312 := by
  have hv' : matrices4.map term = xs := by
    rw [← hm,List.map_map,← hx]
    exact List.map_congr_left fun a ha => compute a (List.all_eq_true.mp ht a ha)
  refine ⟨by simpa using valid,?_⟩
  rw [List.map_singleton,List.sum_singleton,contribution,dite_eq_left valid]
  exact diagonal.trans (by rw [hv',hv])

#print axioms result

end Gruppen2048.Binary.Third.Small.Full
