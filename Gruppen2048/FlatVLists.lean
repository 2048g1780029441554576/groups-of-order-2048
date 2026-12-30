module
public import Gruppen2048.FlatVListBlock0
public import Gruppen2048.FlatVListBlock1
public import Gruppen2048.FlatVListBlock2
public import Gruppen2048.FlatVListBlock3
public import Gruppen2048.FlatVListBlock4
public import Gruppen2048.FlatVListBlock5
public import Gruppen2048.FlatVListBlock6
public import Gruppen2048.FlatVListBlock7

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem book_test (i : Index) : (book i).Check (ledger i) ∧ (¬ Active i → QuietBook i (ledger i)) := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e
  · exact book_ok0
  · exact book_ok64
  · exact book_ok16
  · exact book_ok80
  · exact book_ok1
  · exact book_ok65
  · exact book_ok17
  · exact book_ok81
  · exact book_ok2
  · exact book_ok66
  · exact book_ok18
  · exact book_ok82
  · exact book_ok3
  · exact book_ok67
  · exact book_ok19
  · exact book_ok83
  · exact book_ok4
  · exact book_ok68
  · exact book_ok20
  · exact book_ok84
  · exact book_ok5
  · exact book_ok69
  · exact book_ok21
  · exact book_ok85
  · exact book_ok6
  · exact book_ok70
  · exact book_ok22
  · exact book_ok86
  · exact book_ok7
  · exact book_ok71
  · exact book_ok23
  · exact book_ok87
  · exact book_ok8
  · exact book_ok72
  · exact book_ok24
  · exact book_ok88
  · exact book_ok9
  · exact book_ok73
  · exact book_ok25
  · exact book_ok89
  · exact book_ok10
  · exact book_ok74
  · exact book_ok26
  · exact book_ok90
  · exact book_ok11
  · exact book_ok75
  · exact book_ok27
  · exact book_ok91
  · exact book_ok12
  · exact book_ok76
  · exact book_ok28
  · exact book_ok92
  · exact book_ok13
  · exact book_ok77
  · exact book_ok29
  · exact book_ok93
  · exact book_ok14
  · exact book_ok78
  · exact book_ok30
  · exact book_ok94
  · exact book_ok15
  · exact book_ok79
  · exact book_ok31
  · exact book_ok95

theorem Ordered.active_index {i : Index} {p : Triple i.N} (h : Ordered p) : Active i :=
  h.active (ledger_checked i) (book_test i).2

theorem Ordered.listed {i : Index} {p : Triple i.N} (h : Ordered p) :
    ∃ r s t : Fin (book i).len, view p.r.α = face i ((book i).tagAt r) ∧
      view p.s.α = face i ((book i).tagAt s) ∧ view p.t.α = face i ((book i).tagAt t) := by
  have hc := (book_test i).1
  obtain ⟨r,hr⟩ := ListOf.complete (ledger_checked i) hc h.one h.r (h.phi _ (by simp [rows]))
  obtain ⟨s,hs⟩ := ListOf.complete (ledger_checked i) hc h.two h.s (h.phi _ (by simp [rows]))
  obtain ⟨t,ht⟩ := ListOf.complete (ledger_checked i) hc h.three h.t (h.phi _ (by simp [rows]))
  exact ⟨r,s,t,hr,hs,ht⟩

#print axioms Ordered.active_index
#print axioms Ordered.listed

end Gruppen2048.Flat.V
