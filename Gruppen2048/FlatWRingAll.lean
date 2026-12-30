module
public import Gruppen2048.FlatWRing0
public import Gruppen2048.FlatWRing1
public import Gruppen2048.FlatWRing2
public import Gruppen2048.FlatWRing3
public import Gruppen2048.FlatWRing4
public import Gruppen2048.FlatWRing5
public import Gruppen2048.FlatWRing6
public import Gruppen2048.FlatWRing7
public import Gruppen2048.FlatWRing8
public import Gruppen2048.FlatWRing9
public import Gruppen2048.FlatWRing10
public import Gruppen2048.FlatWRing11
public import Gruppen2048.FlatWRing12
public import Gruppen2048.FlatWRing13
public import Gruppen2048.FlatWRing14
public import Gruppen2048.FlatWRing15
public import Gruppen2048.FlatWRing16
public import Gruppen2048.FlatWRing17
public import Gruppen2048.FlatWRing18
public import Gruppen2048.FlatWRing19
public import Gruppen2048.FlatWRing20
public import Gruppen2048.FlatWRing21
public import Gruppen2048.FlatWRing22
public import Gruppen2048.FlatWRing23
public import Gruppen2048.FlatWRing24
public import Gruppen2048.FlatWRing25
public import Gruppen2048.FlatWRing26
public import Gruppen2048.FlatWRing27
public import Gruppen2048.FlatWRing28
public import Gruppen2048.FlatWRing29
public import Gruppen2048.FlatWRing30
public import Gruppen2048.FlatWRing31
public import Gruppen2048.FlatWRing32
public import Gruppen2048.FlatWRing33
public import Gruppen2048.FlatWRing34
public import Gruppen2048.FlatWRing35
public import Gruppen2048.FlatWRing36
public import Gruppen2048.FlatWRing37
public import Gruppen2048.FlatWRing38
public import Gruppen2048.FlatWRing39
public import Gruppen2048.FlatWRing40
public import Gruppen2048.FlatWRing41
public import Gruppen2048.FlatWRing42
public import Gruppen2048.FlatWRing43
public import Gruppen2048.FlatWRing44
public import Gruppen2048.FlatWRing45
public import Gruppen2048.FlatWRing46
public import Gruppen2048.FlatWRing47
public import Gruppen2048.FlatWRing48
public import Gruppen2048.FlatWRing49
public import Gruppen2048.FlatWRing50
public import Gruppen2048.FlatWRing51
public import Gruppen2048.FlatWRing52
public import Gruppen2048.FlatWRing53
public import Gruppen2048.FlatWRing54
public import Gruppen2048.FlatWRing55
public import Gruppen2048.FlatWRing56
public import Gruppen2048.FlatWRing57
public import Gruppen2048.FlatWRing58
public import Gruppen2048.FlatWRing59
public import Gruppen2048.FlatWRing60
public import Gruppen2048.FlatWRing61
public import Gruppen2048.FlatWRing62
public import Gruppen2048.FlatWRing63
public import Gruppen2048.FlatWRing64
public import Gruppen2048.FlatWRing65
public import Gruppen2048.FlatWRing66
public import Gruppen2048.FlatWRing67
public import Gruppen2048.FlatWRing68
public import Gruppen2048.FlatWRing69
public import Gruppen2048.FlatWRing70
public import Gruppen2048.FlatWRing71
public import Gruppen2048.FlatWRing72

@[expose] public section
namespace Gruppen2048.Flat.V.Forest
open Binary Chain PC
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem allRing : data.loops.Band 0 6994 0 :=
  (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join checkedRing0 checkedRing1) (Job.Band.join checkedRing2 checkedRing3)) (Job.Band.join (Job.Band.join checkedRing4 checkedRing5) (Job.Band.join checkedRing6 (Job.Band.join checkedRing7 checkedRing8)))) (Job.Band.join (Job.Band.join (Job.Band.join checkedRing9 checkedRing10) (Job.Band.join checkedRing11 checkedRing12)) (Job.Band.join (Job.Band.join checkedRing13 checkedRing14) (Job.Band.join checkedRing15 (Job.Band.join checkedRing16 checkedRing17))))) (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join checkedRing18 checkedRing19) (Job.Band.join checkedRing20 checkedRing21)) (Job.Band.join (Job.Band.join checkedRing22 checkedRing23) (Job.Band.join checkedRing24 (Job.Band.join checkedRing25 checkedRing26)))) (Job.Band.join (Job.Band.join (Job.Band.join checkedRing27 checkedRing28) (Job.Band.join checkedRing29 checkedRing30)) (Job.Band.join (Job.Band.join checkedRing31 checkedRing32) (Job.Band.join checkedRing33 (Job.Band.join checkedRing34 checkedRing35)))))) (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join checkedRing36 checkedRing37) (Job.Band.join checkedRing38 checkedRing39)) (Job.Band.join (Job.Band.join checkedRing40 checkedRing41) (Job.Band.join checkedRing42 (Job.Band.join checkedRing43 checkedRing44)))) (Job.Band.join (Job.Band.join (Job.Band.join checkedRing45 checkedRing46) (Job.Band.join checkedRing47 checkedRing48)) (Job.Band.join (Job.Band.join checkedRing49 checkedRing50) (Job.Band.join checkedRing51 (Job.Band.join checkedRing52 checkedRing53))))) (Job.Band.join (Job.Band.join (Job.Band.join (Job.Band.join checkedRing54 checkedRing55) (Job.Band.join checkedRing56 checkedRing57)) (Job.Band.join (Job.Band.join checkedRing58 checkedRing59) (Job.Band.join checkedRing60 (Job.Band.join checkedRing61 checkedRing62)))) (Job.Band.join (Job.Band.join (Job.Band.join checkedRing63 checkedRing64) (Job.Band.join checkedRing65 (Job.Band.join checkedRing66 checkedRing67))) (Job.Band.join (Job.Band.join checkedRing68 checkedRing69) (Job.Band.join checkedRing70 (Job.Band.join checkedRing71 checkedRing72)))))))

end Gruppen2048.Flat.V.Forest
