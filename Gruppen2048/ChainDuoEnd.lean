module

public import Gruppen2048.ChainDuoTotal
public import Gruppen2048.FlatTargets
public import Gruppen2048.ChainFall44

/-! # [4,4,1,1,1] -/

@[expose] public section

namespace Gruppen2048.Chain

theorem profile_44111 : profileCount [4,4,1,1,1] = 510171 := (Flat.reduce_44111 fall44).mpr Two.Duo.labels44

end Gruppen2048.Chain
