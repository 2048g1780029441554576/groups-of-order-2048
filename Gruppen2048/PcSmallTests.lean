module

public import Gruppen2048.PcSeparate
public import Gruppen2048.PcLevels

@[expose] public section

namespace Gruppen2048.PC.Nine

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem k2_5_2 : Value (Probe.killed 2).count r5_2 16 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_5_3 : Value (Probe.killed 2).count r5_3 32 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_5_4 : Value (Probe.killed 2).count r5_4 24 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_5_8 : Value (Probe.killed 2).count r5_8 16 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_5_10 : Value (Probe.killed 2).count r5_10 24 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_6_4 : Value (Probe.killed 2).count r6_4 48 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

theorem k2_6_7 : Value (Probe.killed 2).count r6_7 64 :=
  Value.of_eq (by decide +kernel) (by decide +kernel)

end Gruppen2048.PC.Nine
