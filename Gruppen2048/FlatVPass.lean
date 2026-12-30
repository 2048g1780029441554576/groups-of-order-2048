module
public import Gruppen2048.FlatVWaves0
public import Gruppen2048.FlatVWaves64
public import Gruppen2048.FlatVWaves16
public import Gruppen2048.FlatVWaves80
public import Gruppen2048.FlatVWaves3
public import Gruppen2048.FlatVWaves67
public import Gruppen2048.FlatVWaves19
public import Gruppen2048.FlatVWaves83
public import Gruppen2048.FlatVWaves4
public import Gruppen2048.FlatVWaves68
public import Gruppen2048.FlatVWaves20
public import Gruppen2048.FlatVWaves84
public import Gruppen2048.FlatVWaves7
public import Gruppen2048.FlatVWaves71
public import Gruppen2048.FlatVWaves23
public import Gruppen2048.FlatVWaves87
public import Gruppen2048.FlatVWaves8
public import Gruppen2048.FlatVWaves72
public import Gruppen2048.FlatVWaves24
public import Gruppen2048.FlatVWaves88
public import Gruppen2048.FlatVWaves11
public import Gruppen2048.FlatVWaves75
public import Gruppen2048.FlatVWaves27
public import Gruppen2048.FlatVWaves91
public import Gruppen2048.FlatVWaves12
public import Gruppen2048.FlatVWaves76
public import Gruppen2048.FlatVWaves28
public import Gruppen2048.FlatVWaves92
public import Gruppen2048.FlatVWaves15
public import Gruppen2048.FlatVWaves79
public import Gruppen2048.FlatVWaves31
public import Gruppen2048.FlatVWaves95

@[expose] public section
namespace Gruppen2048.Flat.V
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem accepted (s : Site) : s.Confirm (Tab.value (atlas s.i) s.n.val) := by
  obtain ⟨⟨l,r,e⟩,hi,n⟩ := s
  fin_cases l <;> cases r <;> cases e
  · exact Tab.Band.finish wave_0 n
  · exact Tab.Band.finish wave_64 n
  · exact Tab.Band.finish wave_16 n
  · exact Tab.Band.finish wave_80 n
  · exact ((by decide +kernel : ¬ Active ⟨1,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨1,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨1,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨1,true,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨2,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨2,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨2,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨2,true,true⟩) hi).elim
  · exact Tab.Band.finish wave_3 n
  · exact Tab.Band.finish wave_67 n
  · exact Tab.Band.finish wave_19 n
  · exact Tab.Band.finish wave_83 n
  · exact Tab.Band.finish wave_4 n
  · exact Tab.Band.finish wave_68 n
  · exact Tab.Band.finish wave_20 n
  · exact Tab.Band.finish wave_84 n
  · exact ((by decide +kernel : ¬ Active ⟨5,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨5,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨5,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨5,true,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨6,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨6,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨6,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨6,true,true⟩) hi).elim
  · exact Tab.Band.finish wave_7 n
  · exact Tab.Band.finish wave_71 n
  · exact Tab.Band.finish wave_23 n
  · exact Tab.Band.finish wave_87 n
  · exact Tab.Band.finish wave_8 n
  · exact Tab.Band.finish wave_72 n
  · exact Tab.Band.finish wave_24 n
  · exact Tab.Band.finish wave_88 n
  · exact ((by decide +kernel : ¬ Active ⟨9,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨9,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨9,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨9,true,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨10,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨10,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨10,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨10,true,true⟩) hi).elim
  · exact Tab.Band.finish wave_11 n
  · exact Tab.Band.finish wave_75 n
  · exact Tab.Band.finish wave_27 n
  · exact Tab.Band.finish wave_91 n
  · exact Tab.Band.finish wave_12 n
  · exact Tab.Band.finish wave_76 n
  · exact Tab.Band.finish wave_28 n
  · exact Tab.Band.finish wave_92 n
  · exact ((by decide +kernel : ¬ Active ⟨13,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨13,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨13,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨13,true,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨14,false,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨14,false,true⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨14,true,false⟩) hi).elim
  · exact ((by decide +kernel : ¬ Active ⟨14,true,true⟩) hi).elim
  · exact Tab.Band.finish wave_15 n
  · exact Tab.Band.finish wave_79 n
  · exact Tab.Band.finish wave_31 n
  · exact Tab.Band.finish wave_95 n

#print axioms accepted

end Gruppen2048.Flat.V
