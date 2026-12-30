module
public import Gruppen2048.ChainFall52
public import Gruppen2048.FlatLCount

@[expose] public section
namespace Gruppen2048.Flat

/-- 2659 Gruppen im ersten und 1076 im zweiten Fall. -/
theorem exact_521111 : profileCount [5,2,1,1,1,1] = 3735 :=
  (reduce_521111 Chain.fall52).mpr exact521111

end Gruppen2048.Flat
