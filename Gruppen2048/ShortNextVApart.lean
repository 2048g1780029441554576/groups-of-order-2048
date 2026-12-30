module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVGlue
public import Gruppen2048.ShortNextVPivots
public import Gruppen2048.ShortNextVRows0
public import Gruppen2048.ShortNextVRows1
public import Gruppen2048.ShortNextVRows10
public import Gruppen2048.ShortNextVRows11
public import Gruppen2048.ShortNextVRows12
public import Gruppen2048.ShortNextVRows13
public import Gruppen2048.ShortNextVRows14
public import Gruppen2048.ShortNextVRows15
public import Gruppen2048.ShortNextVRows16
public import Gruppen2048.ShortNextVRows17
public import Gruppen2048.ShortNextVRows18
public import Gruppen2048.ShortNextVRows19
public import Gruppen2048.ShortNextVRows2
public import Gruppen2048.ShortNextVRows20
public import Gruppen2048.ShortNextVRows21
public import Gruppen2048.ShortNextVRows22
public import Gruppen2048.ShortNextVRows23
public import Gruppen2048.ShortNextVRows24
public import Gruppen2048.ShortNextVRows25
public import Gruppen2048.ShortNextVRows26
public import Gruppen2048.ShortNextVRows27
public import Gruppen2048.ShortNextVRows28
public import Gruppen2048.ShortNextVRows29
public import Gruppen2048.ShortNextVRows3
public import Gruppen2048.ShortNextVRows30
public import Gruppen2048.ShortNextVRows31
public import Gruppen2048.ShortNextVRows32
public import Gruppen2048.ShortNextVRows33
public import Gruppen2048.ShortNextVRows34
public import Gruppen2048.ShortNextVRows35
public import Gruppen2048.ShortNextVRows36
public import Gruppen2048.ShortNextVRows37
public import Gruppen2048.ShortNextVRows38
public import Gruppen2048.ShortNextVRows39
public import Gruppen2048.ShortNextVRows4
public import Gruppen2048.ShortNextVRows40
public import Gruppen2048.ShortNextVRows41
public import Gruppen2048.ShortNextVRows42
public import Gruppen2048.ShortNextVRows43
public import Gruppen2048.ShortNextVRows44
public import Gruppen2048.ShortNextVRows45
public import Gruppen2048.ShortNextVRows46
public import Gruppen2048.ShortNextVRows47
public import Gruppen2048.ShortNextVRows48
public import Gruppen2048.ShortNextVRows49
public import Gruppen2048.ShortNextVRows5
public import Gruppen2048.ShortNextVRows50
public import Gruppen2048.ShortNextVRows51
public import Gruppen2048.ShortNextVRows52
public import Gruppen2048.ShortNextVRows53
public import Gruppen2048.ShortNextVRows54
public import Gruppen2048.ShortNextVRows55
public import Gruppen2048.ShortNextVRows56
public import Gruppen2048.ShortNextVRows57
public import Gruppen2048.ShortNextVRows58
public import Gruppen2048.ShortNextVRows59
public import Gruppen2048.ShortNextVRows6
public import Gruppen2048.ShortNextVRows60
public import Gruppen2048.ShortNextVRows61
public import Gruppen2048.ShortNextVRows62
public import Gruppen2048.ShortNextVRows63
public import Gruppen2048.ShortNextVRows64
public import Gruppen2048.ShortNextVRows65
public import Gruppen2048.ShortNextVRows66
public import Gruppen2048.ShortNextVRows67
public import Gruppen2048.ShortNextVRows68
public import Gruppen2048.ShortNextVRows69
public import Gruppen2048.ShortNextVRows7
public import Gruppen2048.ShortNextVRows70
public import Gruppen2048.ShortNextVRows71
public import Gruppen2048.ShortNextVRows72
public import Gruppen2048.ShortNextVRows73
public import Gruppen2048.ShortNextVRows74
public import Gruppen2048.ShortNextVRows75
public import Gruppen2048.ShortNextVRows8
public import Gruppen2048.ShortNextVRows9

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem allRows : LayerRows firstTest 2 shortElem5 bases7 final7 :=
  assembleRows row7_0 row7_1 row7_2 row7_3 row7_4 row7_5 row7_6 row7_7 row7_8 row7_9 row7_10 row7_11 row7_12 row7_13 row7_14 row7_15 row7_16 row7_17 row7_18 row7_19 row7_20 row7_21 row7_22 row7_23 row7_24 row7_25 row7_26 row7_27 row7_28 row7_29 row7_30 row7_31 row7_32 row7_33 row7_34 row7_35 row7_36 row7_37 row7_38 row7_39 row7_40 row7_41 row7_42 row7_43 row7_44 row7_45 row7_46 row7_47 row7_48 row7_49 row7_50 row7_51 row7_52 row7_53 row7_54 row7_55 row7_56 row7_57 row7_58 row7_59 row7_60 row7_61 row7_62 row7_63 row7_64 row7_65 row7_66 row7_67 row7_68 row7_69 row7_70 row7_71 row7_72 row7_73 row7_74 row7_75 row7_76 row7_77 row7_78 row7_79 row7_80 row7_81 row7_82 row7_83 row7_84 row7_85 row7_86 row7_87 row7_88 row7_89 row7_90 row7_91 row7_92 row7_93 row7_94 row7_95 row7_96 row7_97 row7_98 row7_99 row7_100 row7_101 row7_102 row7_103 row7_104 row7_105 row7_106 row7_107 row7_108 row7_109 row7_110 row7_111 row7_112 row7_113 row7_114 row7_115 row7_116 row7_117 row7_118 row7_119 row7_120 row7_121 row7_122 row7_123 row7_124 row7_125 row7_126 row7_127 row7_128 row7_129 row7_130 row7_131 row7_132 row7_133 row7_134 row7_135 row7_136 row7_137 row7_138 row7_139 row7_140 row7_141 row7_142 row7_143 row7_144 row7_145 row7_146 row7_147 row7_148 row7_149 row7_150

theorem apart7 : final7.Pairwise Apart :=
  assembleApart allRows sig7_0 sig7_1 sig7_2 sig7_3 sig7_4 sig7_5 sig7_6 sig7_7 sig7_8 sig7_9 sig7_10 sig7_11 sig7_12 sig7_13 sig7_14 sig7_15 sig7_16 sig7_17 sig7_18 sig7_19 sig7_20 sig7_21 sig7_22 sig7_23 sig7_24 sig7_25 sig7_26 sig7_27 sig7_28 sig7_29 sig7_30 sig7_31 sig7_32 sig7_33 sig7_34 sig7_35 sig7_36 sig7_37 sig7_38 sig7_39 sig7_40 sig7_41 sig7_42 sig7_43 sig7_44 sig7_45 sig7_46 sig7_47 sig7_48 sig7_49 sig7_50 sig7_51 sig7_52 sig7_53 sig7_54 sig7_55 sig7_56 sig7_57 sig7_58 sig7_59 sig7_60 sig7_61 sig7_62 sig7_63 sig7_64 sig7_65 sig7_66 sig7_67 sig7_68 sig7_69 sig7_70 sig7_71 sig7_72 sig7_73 sig7_74 sig7_75 sig7_76 sig7_77 sig7_78 sig7_79 sig7_80 sig7_81 sig7_82 sig7_83 sig7_84 sig7_85 sig7_86 sig7_87 sig7_88 sig7_89 sig7_90 sig7_91 sig7_92 sig7_93 sig7_94 sig7_95 sig7_96 sig7_97 sig7_98 sig7_99 sig7_100 sig7_101 sig7_102 sig7_103 sig7_104 sig7_105 sig7_106 sig7_107 sig7_108 sig7_109 sig7_110 sig7_111 sig7_112 sig7_113 sig7_114 sig7_115 sig7_116 sig7_117 sig7_118 sig7_119 sig7_120 sig7_121 sig7_122 sig7_123 sig7_124 sig7_125 sig7_126 sig7_127 sig7_128 sig7_129 sig7_130 sig7_131 sig7_132 sig7_133 sig7_134 sig7_135 sig7_136 sig7_137 sig7_138 sig7_139 sig7_140 sig7_141 sig7_142 sig7_143 sig7_144 sig7_145 sig7_146 sig7_147 sig7_148 sig7_149 sig7_150

end Gruppen2048.PC.ShortNextV
