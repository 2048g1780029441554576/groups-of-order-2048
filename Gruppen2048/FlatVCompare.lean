module
public import Gruppen2048.FlatVGTest0
public import Gruppen2048.FlatVGTest64
public import Gruppen2048.FlatVGTest16
public import Gruppen2048.FlatVGTest80
public import Gruppen2048.FlatVGTest3
public import Gruppen2048.FlatVGTest67
public import Gruppen2048.FlatVGTest19
public import Gruppen2048.FlatVGTest83
public import Gruppen2048.FlatVGTest4
public import Gruppen2048.FlatVGTest68
public import Gruppen2048.FlatVGTest20
public import Gruppen2048.FlatVGTest84
public import Gruppen2048.FlatVGTest7
public import Gruppen2048.FlatVGTest71
public import Gruppen2048.FlatVGTest23
public import Gruppen2048.FlatVGTest87
public import Gruppen2048.FlatVGTest8
public import Gruppen2048.FlatVGTest72
public import Gruppen2048.FlatVGTest24
public import Gruppen2048.FlatVGTest88
public import Gruppen2048.FlatVGTest11
public import Gruppen2048.FlatVGTest75
public import Gruppen2048.FlatVGTest27
public import Gruppen2048.FlatVGTest91
public import Gruppen2048.FlatVGTest12
public import Gruppen2048.FlatVGTest76
public import Gruppen2048.FlatVGTest28
public import Gruppen2048.FlatVGTest92
public import Gruppen2048.FlatVGTest15
public import Gruppen2048.FlatVGTest79
public import Gruppen2048.FlatVGTest31
public import Gruppen2048.FlatVGTest95

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem comparison (i : Index) : Active i → (geometry i).Good i := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e
  · exact fun _ => geo_test0
  · exact fun _ => geo_test64
  · exact fun _ => geo_test16
  · exact fun _ => geo_test80
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,true⟩) hn).elim
  · exact fun _ => geo_test3
  · exact fun _ => geo_test67
  · exact fun _ => geo_test19
  · exact fun _ => geo_test83
  · exact fun _ => geo_test4
  · exact fun _ => geo_test68
  · exact fun _ => geo_test20
  · exact fun _ => geo_test84
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,true⟩) hn).elim
  · exact fun _ => geo_test7
  · exact fun _ => geo_test71
  · exact fun _ => geo_test23
  · exact fun _ => geo_test87
  · exact fun _ => geo_test8
  · exact fun _ => geo_test72
  · exact fun _ => geo_test24
  · exact fun _ => geo_test88
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,true⟩) hn).elim
  · exact fun _ => geo_test11
  · exact fun _ => geo_test75
  · exact fun _ => geo_test27
  · exact fun _ => geo_test91
  · exact fun _ => geo_test12
  · exact fun _ => geo_test76
  · exact fun _ => geo_test28
  · exact fun _ => geo_test92
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,true⟩) hn).elim
  · exact fun _ => geo_test15
  · exact fun _ => geo_test79
  · exact fun _ => geo_test31
  · exact fun _ => geo_test95

#print axioms comparison

end Gruppen2048.Flat.V
