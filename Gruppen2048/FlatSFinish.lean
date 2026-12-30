module
public import Gruppen2048.ChainFall62
public import Gruppen2048.FlatSCount

@[expose] public section
namespace Gruppen2048.Flat

/-- 11 942 Gruppen im ersten und 459 im zweiten Fall. -/
theorem exact_62111 : profileCount [6,2,1,1,1] = 12401 :=
  (reduce_62111 Chain.fall62).mpr exact62111

end Gruppen2048.Flat
