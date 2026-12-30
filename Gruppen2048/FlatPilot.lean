module

public import Gruppen2048.FlatAudit0
public import Gruppen2048.FlatAudit1
public import Gruppen2048.FlatAudit2
public import Gruppen2048.Pc42111BaseInit

@[expose] public section

namespace Gruppen2048.Flat

open PC.FourTwo

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

theorem all9 : final9.all checked = true := by
  have he : final9 = (final9.drop 0).take 256 ++ (final9.drop 256).take 256 ++
      (final9.drop 512).take 256 := by decide +kernel
  rw [he,List.all_append,List.all_append,audit0,audit1,audit2]
  rfl

theorem long9 : (final9.filter long).length = 588 := by decide +kernel

theorem short9 : (final9.filter (fun r => !long r)).length = 178 := by decide +kernel

end Gruppen2048.Flat
