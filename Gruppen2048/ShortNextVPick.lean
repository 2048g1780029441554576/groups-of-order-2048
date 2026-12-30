module
public import Gruppen2048.ShortNextVInit

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree
set_option maxRecDepth 65536

def chooseBits (x : ℕ) (as : List ℕ) :=
  as.foldr (fun a z => if x &&& a = 0 then z else a ^^^ z) 0

theorem chooseBits_mem (x : ℕ) (as : List ℕ) : chooseBits x as ∈ combos as := by
  induction as with
  | nil => simp [chooseBits,combos]
  | cons a as ih =>
    rw [combos_cons_eq_append]
    change (if x &&& a = 0 then chooseBits x as else a ^^^ chooseBits x as) ∈ _
    split
    · exact List.mem_append_left _ ih
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def verifyMask (v : ℕ) : Bool :=
  (chooseBits v [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] == v) &&
    (v &&& 32767 != 0)

theorem rowByBits {rs : Code} {bs : List ℕ} {ps : List (ℕ × List ℕ)}
    (hl : bs.length = 2) (ha : (combos bs).tail.all verifyMask = true)
    (hc : listedCheck shortElem5 rs bs (combos bs).tail ps = true) :
    LayerRow firstTest 2 shortElem5 bs rs := by
  have hh : ∀ a ∈ (combos bs).tail, a ∈ viable shortElem5 firstTest := by
    rw [viable5]
    intro a hm
    obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha a hm)
    have h := chooseBits_mem a [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384]
    rw [beq_iff_eq.mp he] at h
    exact List.mem_filter.mpr ⟨h,hp⟩
  apply LayerRow.of_check (ps := ps) shortElem5_bounded hl
  · exact List.all_eq_true.mpr (fun x hx => (List.mem_filter.mp (hh x hx)).2)
  · simp only [showCheck, listedCheck, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
      at hc ⊢
    exact ⟨hc.1,fun a h => ⟨(List.mem_filter.mp (hh a h)).1,(hc.2 a h).2⟩⟩

#print axioms rowByBits
end Gruppen2048.PC.ShortNextV
