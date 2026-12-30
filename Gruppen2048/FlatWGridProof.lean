module
public import Gruppen2048.FlatWOrder

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

namespace Steps
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem distinct16 : distinct ⟨0,true,false⟩ := by decide +kernel
theorem distinct64 : distinct ⟨0,false,true⟩ := by decide +kernel
theorem distinct80 : distinct ⟨0,true,true⟩ := by decide +kernel
theorem distinct3 : distinct ⟨3,false,false⟩ := by decide +kernel
theorem distinct19 : distinct ⟨3,true,false⟩ := by decide +kernel
theorem distinct67 : distinct ⟨3,false,true⟩ := by decide +kernel
theorem distinct83 : distinct ⟨3,true,true⟩ := by decide +kernel
theorem distinct4 : distinct ⟨4,false,false⟩ := by decide +kernel
theorem distinct20 : distinct ⟨4,true,false⟩ := by decide +kernel
theorem distinct68 : distinct ⟨4,false,true⟩ := by decide +kernel
theorem distinct84 : distinct ⟨4,true,true⟩ := by decide +kernel
theorem distinct7 : distinct ⟨7,false,false⟩ := by decide +kernel
theorem distinct23 : distinct ⟨7,true,false⟩ := by decide +kernel
theorem distinct71 : distinct ⟨7,false,true⟩ := by decide +kernel
theorem distinct87 : distinct ⟨7,true,true⟩ := by decide +kernel
theorem distinct8 : distinct ⟨8,false,false⟩ := by decide +kernel
theorem distinct24 : distinct ⟨8,true,false⟩ := by decide +kernel
theorem distinct72 : distinct ⟨8,false,true⟩ := by decide +kernel
theorem distinct88 : distinct ⟨8,true,true⟩ := by decide +kernel
theorem distinct11 : distinct ⟨11,false,false⟩ := by decide +kernel
theorem distinct27 : distinct ⟨11,true,false⟩ := by decide +kernel
theorem distinct75 : distinct ⟨11,false,true⟩ := by decide +kernel
theorem distinct91 : distinct ⟨11,true,true⟩ := by decide +kernel
theorem distinct12 : distinct ⟨12,false,false⟩ := by decide +kernel
theorem distinct28 : distinct ⟨12,true,false⟩ := by decide +kernel
theorem distinct76 : distinct ⟨12,false,true⟩ := by decide +kernel
theorem distinct92 : distinct ⟨12,true,true⟩ := by decide +kernel
theorem distinct15 : distinct ⟨15,false,false⟩ := by decide +kernel
theorem distinct31 : distinct ⟨15,true,false⟩ := by decide +kernel
theorem distinct79 : distinct ⟨15,false,true⟩ := by decide +kernel
theorem distinct95 : distinct ⟨15,true,true⟩ := by decide +kernel

theorem distinct_all (i : Index) : Active i → distinct i := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e
  · exact fun _ => distinct0
  · exact fun _ => distinct64
  · exact fun _ => distinct16
  · exact fun _ => distinct80
  · exact fun h => (by decide +kernel : ¬Active ⟨1,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨1,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨1,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨1,true,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨2,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨2,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨2,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨2,true,true⟩) h |>.elim
  · exact fun _ => distinct3
  · exact fun _ => distinct67
  · exact fun _ => distinct19
  · exact fun _ => distinct83
  · exact fun _ => distinct4
  · exact fun _ => distinct68
  · exact fun _ => distinct20
  · exact fun _ => distinct84
  · exact fun h => (by decide +kernel : ¬Active ⟨5,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨5,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨5,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨5,true,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨6,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨6,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨6,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨6,true,true⟩) h |>.elim
  · exact fun _ => distinct7
  · exact fun _ => distinct71
  · exact fun _ => distinct23
  · exact fun _ => distinct87
  · exact fun _ => distinct8
  · exact fun _ => distinct72
  · exact fun _ => distinct24
  · exact fun _ => distinct88
  · exact fun h => (by decide +kernel : ¬Active ⟨9,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨9,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨9,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨9,true,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨10,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨10,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨10,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨10,true,true⟩) h |>.elim
  · exact fun _ => distinct11
  · exact fun _ => distinct75
  · exact fun _ => distinct27
  · exact fun _ => distinct91
  · exact fun _ => distinct12
  · exact fun _ => distinct76
  · exact fun _ => distinct28
  · exact fun _ => distinct92
  · exact fun h => (by decide +kernel : ¬Active ⟨13,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨13,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨13,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨13,true,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨14,false,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨14,false,true⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨14,true,false⟩) h |>.elim
  · exact fun h => (by decide +kernel : ¬Active ⟨14,true,true⟩) h |>.elim
  · exact fun _ => distinct15
  · exact fun _ => distinct79
  · exact fun _ => distinct31
  · exact fun _ => distinct95

theorem id_strict {i : Index} (h : Active i) {a b} (ha : a < b) (hb : b < (grids i).size) :
    (tags i a).id < (tags i b).id := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hh := (distinct_all i h ⟨b,by omega⟩).2 hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl|e
    · exact hh
    exact (ih e (by omega)).trans hh

theorem id_inj {i : Index} (h : Active i) {a b : Fin (grids i).size}
    (e : (tags i a.val).id = (tags i b.val).id) : a = b := by
  rcases Nat.lt_trichotomy a.val b.val with ha|ha|ha
  · exact ((id_strict h ha b.isLt).ne e).elim
  · exact Fin.ext ha
  exact ((id_strict h ha a.isLt).ne e.symm).elim

#print axioms id_inj
end Steps
end Gruppen2048.Flat.V
