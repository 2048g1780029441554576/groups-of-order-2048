module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVApart
public import Gruppen2048.ShortNextVCover
public import Gruppen2048.ShortNextVGlue
public import Gruppen2048.ShortNextVPivots

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem stage7 : Stage [5,2] (growsLayer 5 2) final7 :=
  assembleStage allRows coverage7

theorem eightParents {ks0 ks1 ks2 ks4 ks13 ks15 ks19 ks27 : List Code}
    (h0 : Piece [5,2] 2 r7_0 ks0)
    (h1 : Piece [5,2] 2 r7_1 ks1)
    (h2 : Piece [5,2] 2 r7_2 ks2)
    (h4 : Piece [5,2] 2 r7_4 ks4)
    (h13 : Piece [5,2] 2 r7_13 ks13)
    (h15 : Piece [5,2] 2 r7_15 ks15)
    (h19 : Piece [5,2] 2 r7_19 ks19)
    (h27 : Piece [5,2] 2 r7_27 ks27)
    : Stage [5,2,2] (growsLayer 7 2) (((((ks0 ++ ks1) ++ ks2) ++ ks4) ++ (ks13 ++ ks15)) ++ (ks19 ++ ks27)) ∧ (((((ks0 ++ ks1) ++ ks2) ++ ks4) ++ (ks13 ++ ks15)) ++ (ks19 ++ ks27)).Pairwise Apart :=
  assembleEight stage7 apart7
    empty7_3 empty7_5 empty7_6 empty7_7 empty7_8 empty7_9 empty7_10 empty7_11 empty7_12 empty7_14 empty7_16 empty7_17 empty7_18 empty7_20 empty7_21 empty7_22 empty7_23 empty7_24 empty7_25 empty7_26 empty7_28 empty7_29 empty7_30 empty7_31 empty7_32 empty7_33 empty7_34 empty7_35 empty7_36 empty7_37 empty7_38 empty7_39 empty7_40 empty7_41 empty7_42 empty7_43 empty7_44 empty7_45 empty7_46 empty7_47 empty7_48 empty7_49 empty7_50 empty7_51 empty7_52 empty7_53 empty7_54 empty7_55 empty7_56 empty7_57 empty7_58 empty7_59 empty7_60 empty7_61 empty7_62 empty7_63 empty7_64 empty7_65 empty7_66 empty7_67 empty7_68 empty7_69 empty7_70 empty7_71 empty7_72 empty7_73 empty7_74 empty7_75 empty7_76 empty7_77 empty7_78 empty7_79 empty7_80 empty7_81 empty7_82 empty7_83 empty7_84 empty7_85 empty7_86 empty7_87 empty7_88 empty7_89 empty7_90 empty7_91 empty7_92 empty7_93 empty7_94 empty7_95 empty7_96 empty7_97 empty7_98 empty7_99 empty7_100 empty7_101 empty7_102 empty7_103 empty7_104 empty7_105 empty7_106 empty7_107 empty7_108 empty7_109 empty7_110 empty7_111 empty7_112 empty7_113 empty7_114 empty7_115 empty7_116 empty7_117 empty7_118 empty7_119 empty7_120 empty7_121 empty7_122 empty7_123 empty7_124 empty7_125 empty7_126 empty7_127 empty7_128 empty7_129 empty7_130 empty7_131 empty7_132 empty7_133 empty7_134 empty7_135 empty7_136 empty7_137 empty7_138 empty7_139 empty7_140 empty7_141 empty7_142 empty7_143 empty7_144 empty7_145 empty7_146 empty7_147 empty7_148 empty7_149 empty7_150
    h0 h1 h2 h4 h13 h15 h19 h27

end Gruppen2048.PC.ShortNextV
