module
public import Gruppen2048.FlatVQuickPilot
public import Gruppen2048.FlatVQuickTest0
public import Gruppen2048.FlatVQuickTest1
public import Gruppen2048.FlatVQuickTest2
public import Gruppen2048.FlatVQuickTest3
public import Gruppen2048.FlatVQuickTest4
public import Gruppen2048.FlatVQuickTest5
public import Gruppen2048.FlatVQuickTest6
public import Gruppen2048.FlatVQuickTest7

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem quick_test (i : Index) : Active i → AllQuick i := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e
  · exact fun _ => quick0
  · exact fun _ => quick64
  · exact fun _ => quick16
  · exact fun _ => quick80
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,true⟩) hn).elim
  · exact fun _ => quick3
  · exact fun _ => quick67
  · exact fun _ => quick19
  · exact fun _ => quick83
  · exact fun _ => quick4
  · exact fun _ => quick68
  · exact fun _ => quick20
  · exact fun _ => quick84
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,true⟩) hn).elim
  · exact fun _ => quick7
  · exact fun _ => quick71
  · exact fun _ => quick23
  · exact fun _ => quick87
  · exact fun _ => quick8
  · exact fun _ => quick72
  · exact fun _ => quick24
  · exact fun _ => quick88
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,true⟩) hn).elim
  · exact fun _ => quick11
  · exact fun _ => quick75
  · exact fun _ => quick27
  · exact fun _ => quick91
  · exact fun _ => quick12
  · exact fun _ => quick76
  · exact fun _ => quick28
  · exact fun _ => quick92
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,true⟩) hn).elim
  · exact fun _ => quick15
  · exact fun _ => quick79
  · exact fun _ => quick31
  · exact fun _ => quick95

#print axioms quick_test

end Gruppen2048.Flat.V
