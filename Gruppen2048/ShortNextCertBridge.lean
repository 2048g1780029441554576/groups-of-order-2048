module
public import Gruppen2048.ShortNextCoordScan

/-! Die obere Inklusion aus FifthLayer.series_step auch für die Fälle,
in denen die umgekehrte Inklusion Kommutatoren als Zeugen benötigt. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext PC LastPair ThirdSingle Chain
open scoped commutatorElement
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}
theorem series_upper [Finite Q] (hp : PC.Presents rs xs) {j k l : ℕ} (hk : k ≤ rs.length) (hl : l ≤ rs.length)
    (hj : series Q j = lastGens xs k) (h1 : sinks rs k l = true) :
    series Q (j+1) ≤ lastGens xs l := by
  have hx := Relations.length hp.rels
  have hw (i : ℕ) (hi : i < xs.length) : PC.word xs (2^i) = xs[i] := PC.word_single xs i hi
  simp only [sinks,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.mem_range,beq_iff_eq] at h1
  have hT : Subgroup.closure {x | x ∈ xs} = ⊤ := by
    have := last_zero hp; rwa [lastGens,List.drop_zero] at this
  have hN : (lastGens xs l).Normal := by
    refine normal_of_gens (lastGens xs l) hT rfl ?_
    intro t ht s hs
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
    obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
    have h := last_div xs l (by omega) ((h1 (l+i) (by omega)).1.resolve_left (by omega) j (by omega))
    rwa [hp.rels.word_mul,hw _ hj,hw _ (by omega)] at h
  obtain ⟨g1,g2⟩ := sink_gens (lastGens xs l) (lastGens xs k) hT rfl (by
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
      have h := last_word xs l (by omega) ((h1 (k+i) (by omega)).2.resolve_left (by omega)).1
      rwa [hp.rels.word_mul,hw _ (by omega)] at h) (by
      intro s hs t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
      have h := last_div xs l (by omega) (((h1 (k+i) (by omega)).2.resolve_left (by omega)).2 j (by omega))
      rwa [hp.rels.word_mul,hp.rels.word_mul,hw _ (by omega),hw _ hj] at h)
  rw [series_succ,hj]
  refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx' g _ => g2 x hx' g)
  rintro _ ⟨x,hx',rfl⟩; exact g1 x hx'

theorem comm_lower (hp : PC.Presents rs xs) {j a b z : ℕ} (hb : PC.word xs b ∈ series Q j)
    (h : PC.mul rs a b = PC.mul rs z (PC.mul rs b a)) : PC.word xs z ∈ series Q (j+1) := by
  have he := congrArg (PC.word xs) h
  simp only [hp.rels.word_mul] at he
  have hh := br_mem hb (PC.word xs a)
  rw [← commutatorElement_inv] at hh
  have hh' := inv_mem hh
  rw [inv_inv,commutatorElement_def,he] at hh'
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using hh'

theorem audit_join {d : Table} {live a b c : ℕ} {l m : List Cert} (len : a + l.length = b)
    (h : audit d live b a l) (k : audit d live c b m) : audit d live c a (l++m) := by
  induction l generalizing a with
  | nil =>
    simp only [List.length_nil,add_zero] at len
    rw [List.nil_append,len]
    exact k
  | cons u l ih =>
    rw [audit,Bool.and_eq_true] at h
    rw [List.cons_append,audit,Bool.and_eq_true]
    exact ⟨h.1,ih (a := a+1) (by simp only [List.length_cons] at len; omega) h.2⟩

#print axioms series_upper
#print axioms comm_lower
#print axioms audit_join
end Gruppen2048.Fifth.ShortNextForms
