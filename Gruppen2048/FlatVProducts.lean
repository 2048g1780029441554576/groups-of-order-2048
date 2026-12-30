module
public import Gruppen2048.FlatVPairs0
public import Gruppen2048.FlatVPairs64
public import Gruppen2048.FlatVPairs16
public import Gruppen2048.FlatVPairs80
public import Gruppen2048.FlatVPairs3
public import Gruppen2048.FlatVPairs67
public import Gruppen2048.FlatVPairs19
public import Gruppen2048.FlatVPairs83
public import Gruppen2048.FlatVPairs4
public import Gruppen2048.FlatVPairs68
public import Gruppen2048.FlatVPairs20
public import Gruppen2048.FlatVPairs84
public import Gruppen2048.FlatVPairs7
public import Gruppen2048.FlatVPairs71
public import Gruppen2048.FlatVPairs23
public import Gruppen2048.FlatVPairs87
public import Gruppen2048.FlatVPairs8
public import Gruppen2048.FlatVPairs72
public import Gruppen2048.FlatVPairs24
public import Gruppen2048.FlatVPairs88
public import Gruppen2048.FlatVPairs11
public import Gruppen2048.FlatVPairs75
public import Gruppen2048.FlatVPairs27
public import Gruppen2048.FlatVPairs91
public import Gruppen2048.FlatVPairs12
public import Gruppen2048.FlatVPairs76
public import Gruppen2048.FlatVPairs28
public import Gruppen2048.FlatVPairs92
public import Gruppen2048.FlatVPairs15
public import Gruppen2048.FlatVPairs79
public import Gruppen2048.FlatVPairs31
public import Gruppen2048.FlatVPairs95

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem products (i : Index) : Active i → Pairs i (pairTable i) := by
  obtain ⟨l,r,e⟩ := i
  fin_cases l <;> cases r <;> cases e
  · exact fun _ => pairs_0
  · exact fun _ => pairs_64
  · exact fun _ => pairs_16
  · exact fun _ => pairs_80
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨1,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨2,true,true⟩) hn).elim
  · exact fun _ => pairs_3
  · exact fun _ => pairs_67
  · exact fun _ => pairs_19
  · exact fun _ => pairs_83
  · exact fun _ => pairs_4
  · exact fun _ => pairs_68
  · exact fun _ => pairs_20
  · exact fun _ => pairs_84
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨5,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨6,true,true⟩) hn).elim
  · exact fun _ => pairs_7
  · exact fun _ => pairs_71
  · exact fun _ => pairs_23
  · exact fun _ => pairs_87
  · exact fun _ => pairs_8
  · exact fun _ => pairs_72
  · exact fun _ => pairs_24
  · exact fun _ => pairs_88
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨9,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨10,true,true⟩) hn).elim
  · exact fun _ => pairs_11
  · exact fun _ => pairs_75
  · exact fun _ => pairs_27
  · exact fun _ => pairs_91
  · exact fun _ => pairs_12
  · exact fun _ => pairs_76
  · exact fun _ => pairs_28
  · exact fun _ => pairs_92
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨13,true,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,false,true⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,false⟩) hn).elim
  · intro hn; exact ((by decide +kernel : ¬ Active ⟨14,true,true⟩) hn).elim
  · exact fun _ => pairs_15
  · exact fun _ => pairs_79
  · exact fun _ => pairs_31
  · exact fun _ => pairs_95

#print axioms products

end Gruppen2048.Flat.V
