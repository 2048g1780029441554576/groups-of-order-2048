module

public import Gruppen2048.ChainKernTotal
public import Gruppen2048.FlatTargets
public import Gruppen2048.ChainFall53

/-! # [5,3,1,1,1] -/

@[expose] public section

namespace Gruppen2048.Chain

theorem profile_53111 : profileCount [5,3,1,1,1] = 1364568 := (Flat.reduce_53111 fall53).mpr Two.labels53

end Gruppen2048.Chain
