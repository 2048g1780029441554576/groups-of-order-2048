module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVPivots
public import Gruppen2048.ShortNextVRange

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem assembleCover
    (full0 : Goal 0 1 32767 starts)
    (full1 : Goal 1 1 32767 bases7)
    (full2 : Goal 2 1 32767 bases7)
    (full35 : Goal 35 1 32767 bases7)
    (full36 : Goal 36 1 32767 bases7)
    (full72 : Goal 72 1 32767 bases7)
    (full616 : Goal 616 1 32767 bases7)
    (full656 : Goal 656 1 32767 bases7)
 : FlagCoverAt [5] 2 shortElem5 bases7 := by
  refine FlagCoverAt.next (firstCover full0) (by decide) shortReady5 viable5
    (j := 1) (by decide) starts_good ?_
  intro bs hb p k G _ cs hc hh
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reaches (r := 1) (by decide) full1 hc hh
  · exact reaches (r := 2) (by decide) full2 hc hh
  · exact reaches (r := 35) (by decide) full35 hc hh
  · exact reaches (r := 36) (by decide) full36 hc hh
  · exact reaches (r := 72) (by decide) full72 hc hh
  · exact reaches (r := 616) (by decide) full616 hc hh
  · exact reaches (r := 656) (by decide) full656 hc hh
theorem assembleRows
    (row7_0 : LayerRow firstTest 2 shortElem5 bs7_0 r7_0)
    (row7_1 : LayerRow firstTest 2 shortElem5 bs7_1 r7_1)
    (row7_2 : LayerRow firstTest 2 shortElem5 bs7_2 r7_2)
    (row7_3 : LayerRow firstTest 2 shortElem5 bs7_3 r7_3)
    (row7_4 : LayerRow firstTest 2 shortElem5 bs7_4 r7_4)
    (row7_5 : LayerRow firstTest 2 shortElem5 bs7_5 r7_5)
    (row7_6 : LayerRow firstTest 2 shortElem5 bs7_6 r7_6)
    (row7_7 : LayerRow firstTest 2 shortElem5 bs7_7 r7_7)
    (row7_8 : LayerRow firstTest 2 shortElem5 bs7_8 r7_8)
    (row7_9 : LayerRow firstTest 2 shortElem5 bs7_9 r7_9)
    (row7_10 : LayerRow firstTest 2 shortElem5 bs7_10 r7_10)
    (row7_11 : LayerRow firstTest 2 shortElem5 bs7_11 r7_11)
    (row7_12 : LayerRow firstTest 2 shortElem5 bs7_12 r7_12)
    (row7_13 : LayerRow firstTest 2 shortElem5 bs7_13 r7_13)
    (row7_14 : LayerRow firstTest 2 shortElem5 bs7_14 r7_14)
    (row7_15 : LayerRow firstTest 2 shortElem5 bs7_15 r7_15)
    (row7_16 : LayerRow firstTest 2 shortElem5 bs7_16 r7_16)
    (row7_17 : LayerRow firstTest 2 shortElem5 bs7_17 r7_17)
    (row7_18 : LayerRow firstTest 2 shortElem5 bs7_18 r7_18)
    (row7_19 : LayerRow firstTest 2 shortElem5 bs7_19 r7_19)
    (row7_20 : LayerRow firstTest 2 shortElem5 bs7_20 r7_20)
    (row7_21 : LayerRow firstTest 2 shortElem5 bs7_21 r7_21)
    (row7_22 : LayerRow firstTest 2 shortElem5 bs7_22 r7_22)
    (row7_23 : LayerRow firstTest 2 shortElem5 bs7_23 r7_23)
    (row7_24 : LayerRow firstTest 2 shortElem5 bs7_24 r7_24)
    (row7_25 : LayerRow firstTest 2 shortElem5 bs7_25 r7_25)
    (row7_26 : LayerRow firstTest 2 shortElem5 bs7_26 r7_26)
    (row7_27 : LayerRow firstTest 2 shortElem5 bs7_27 r7_27)
    (row7_28 : LayerRow firstTest 2 shortElem5 bs7_28 r7_28)
    (row7_29 : LayerRow firstTest 2 shortElem5 bs7_29 r7_29)
    (row7_30 : LayerRow firstTest 2 shortElem5 bs7_30 r7_30)
    (row7_31 : LayerRow firstTest 2 shortElem5 bs7_31 r7_31)
    (row7_32 : LayerRow firstTest 2 shortElem5 bs7_32 r7_32)
    (row7_33 : LayerRow firstTest 2 shortElem5 bs7_33 r7_33)
    (row7_34 : LayerRow firstTest 2 shortElem5 bs7_34 r7_34)
    (row7_35 : LayerRow firstTest 2 shortElem5 bs7_35 r7_35)
    (row7_36 : LayerRow firstTest 2 shortElem5 bs7_36 r7_36)
    (row7_37 : LayerRow firstTest 2 shortElem5 bs7_37 r7_37)
    (row7_38 : LayerRow firstTest 2 shortElem5 bs7_38 r7_38)
    (row7_39 : LayerRow firstTest 2 shortElem5 bs7_39 r7_39)
    (row7_40 : LayerRow firstTest 2 shortElem5 bs7_40 r7_40)
    (row7_41 : LayerRow firstTest 2 shortElem5 bs7_41 r7_41)
    (row7_42 : LayerRow firstTest 2 shortElem5 bs7_42 r7_42)
    (row7_43 : LayerRow firstTest 2 shortElem5 bs7_43 r7_43)
    (row7_44 : LayerRow firstTest 2 shortElem5 bs7_44 r7_44)
    (row7_45 : LayerRow firstTest 2 shortElem5 bs7_45 r7_45)
    (row7_46 : LayerRow firstTest 2 shortElem5 bs7_46 r7_46)
    (row7_47 : LayerRow firstTest 2 shortElem5 bs7_47 r7_47)
    (row7_48 : LayerRow firstTest 2 shortElem5 bs7_48 r7_48)
    (row7_49 : LayerRow firstTest 2 shortElem5 bs7_49 r7_49)
    (row7_50 : LayerRow firstTest 2 shortElem5 bs7_50 r7_50)
    (row7_51 : LayerRow firstTest 2 shortElem5 bs7_51 r7_51)
    (row7_52 : LayerRow firstTest 2 shortElem5 bs7_52 r7_52)
    (row7_53 : LayerRow firstTest 2 shortElem5 bs7_53 r7_53)
    (row7_54 : LayerRow firstTest 2 shortElem5 bs7_54 r7_54)
    (row7_55 : LayerRow firstTest 2 shortElem5 bs7_55 r7_55)
    (row7_56 : LayerRow firstTest 2 shortElem5 bs7_56 r7_56)
    (row7_57 : LayerRow firstTest 2 shortElem5 bs7_57 r7_57)
    (row7_58 : LayerRow firstTest 2 shortElem5 bs7_58 r7_58)
    (row7_59 : LayerRow firstTest 2 shortElem5 bs7_59 r7_59)
    (row7_60 : LayerRow firstTest 2 shortElem5 bs7_60 r7_60)
    (row7_61 : LayerRow firstTest 2 shortElem5 bs7_61 r7_61)
    (row7_62 : LayerRow firstTest 2 shortElem5 bs7_62 r7_62)
    (row7_63 : LayerRow firstTest 2 shortElem5 bs7_63 r7_63)
    (row7_64 : LayerRow firstTest 2 shortElem5 bs7_64 r7_64)
    (row7_65 : LayerRow firstTest 2 shortElem5 bs7_65 r7_65)
    (row7_66 : LayerRow firstTest 2 shortElem5 bs7_66 r7_66)
    (row7_67 : LayerRow firstTest 2 shortElem5 bs7_67 r7_67)
    (row7_68 : LayerRow firstTest 2 shortElem5 bs7_68 r7_68)
    (row7_69 : LayerRow firstTest 2 shortElem5 bs7_69 r7_69)
    (row7_70 : LayerRow firstTest 2 shortElem5 bs7_70 r7_70)
    (row7_71 : LayerRow firstTest 2 shortElem5 bs7_71 r7_71)
    (row7_72 : LayerRow firstTest 2 shortElem5 bs7_72 r7_72)
    (row7_73 : LayerRow firstTest 2 shortElem5 bs7_73 r7_73)
    (row7_74 : LayerRow firstTest 2 shortElem5 bs7_74 r7_74)
    (row7_75 : LayerRow firstTest 2 shortElem5 bs7_75 r7_75)
    (row7_76 : LayerRow firstTest 2 shortElem5 bs7_76 r7_76)
    (row7_77 : LayerRow firstTest 2 shortElem5 bs7_77 r7_77)
    (row7_78 : LayerRow firstTest 2 shortElem5 bs7_78 r7_78)
    (row7_79 : LayerRow firstTest 2 shortElem5 bs7_79 r7_79)
    (row7_80 : LayerRow firstTest 2 shortElem5 bs7_80 r7_80)
    (row7_81 : LayerRow firstTest 2 shortElem5 bs7_81 r7_81)
    (row7_82 : LayerRow firstTest 2 shortElem5 bs7_82 r7_82)
    (row7_83 : LayerRow firstTest 2 shortElem5 bs7_83 r7_83)
    (row7_84 : LayerRow firstTest 2 shortElem5 bs7_84 r7_84)
    (row7_85 : LayerRow firstTest 2 shortElem5 bs7_85 r7_85)
    (row7_86 : LayerRow firstTest 2 shortElem5 bs7_86 r7_86)
    (row7_87 : LayerRow firstTest 2 shortElem5 bs7_87 r7_87)
    (row7_88 : LayerRow firstTest 2 shortElem5 bs7_88 r7_88)
    (row7_89 : LayerRow firstTest 2 shortElem5 bs7_89 r7_89)
    (row7_90 : LayerRow firstTest 2 shortElem5 bs7_90 r7_90)
    (row7_91 : LayerRow firstTest 2 shortElem5 bs7_91 r7_91)
    (row7_92 : LayerRow firstTest 2 shortElem5 bs7_92 r7_92)
    (row7_93 : LayerRow firstTest 2 shortElem5 bs7_93 r7_93)
    (row7_94 : LayerRow firstTest 2 shortElem5 bs7_94 r7_94)
    (row7_95 : LayerRow firstTest 2 shortElem5 bs7_95 r7_95)
    (row7_96 : LayerRow firstTest 2 shortElem5 bs7_96 r7_96)
    (row7_97 : LayerRow firstTest 2 shortElem5 bs7_97 r7_97)
    (row7_98 : LayerRow firstTest 2 shortElem5 bs7_98 r7_98)
    (row7_99 : LayerRow firstTest 2 shortElem5 bs7_99 r7_99)
    (row7_100 : LayerRow firstTest 2 shortElem5 bs7_100 r7_100)
    (row7_101 : LayerRow firstTest 2 shortElem5 bs7_101 r7_101)
    (row7_102 : LayerRow firstTest 2 shortElem5 bs7_102 r7_102)
    (row7_103 : LayerRow firstTest 2 shortElem5 bs7_103 r7_103)
    (row7_104 : LayerRow firstTest 2 shortElem5 bs7_104 r7_104)
    (row7_105 : LayerRow firstTest 2 shortElem5 bs7_105 r7_105)
    (row7_106 : LayerRow firstTest 2 shortElem5 bs7_106 r7_106)
    (row7_107 : LayerRow firstTest 2 shortElem5 bs7_107 r7_107)
    (row7_108 : LayerRow firstTest 2 shortElem5 bs7_108 r7_108)
    (row7_109 : LayerRow firstTest 2 shortElem5 bs7_109 r7_109)
    (row7_110 : LayerRow firstTest 2 shortElem5 bs7_110 r7_110)
    (row7_111 : LayerRow firstTest 2 shortElem5 bs7_111 r7_111)
    (row7_112 : LayerRow firstTest 2 shortElem5 bs7_112 r7_112)
    (row7_113 : LayerRow firstTest 2 shortElem5 bs7_113 r7_113)
    (row7_114 : LayerRow firstTest 2 shortElem5 bs7_114 r7_114)
    (row7_115 : LayerRow firstTest 2 shortElem5 bs7_115 r7_115)
    (row7_116 : LayerRow firstTest 2 shortElem5 bs7_116 r7_116)
    (row7_117 : LayerRow firstTest 2 shortElem5 bs7_117 r7_117)
    (row7_118 : LayerRow firstTest 2 shortElem5 bs7_118 r7_118)
    (row7_119 : LayerRow firstTest 2 shortElem5 bs7_119 r7_119)
    (row7_120 : LayerRow firstTest 2 shortElem5 bs7_120 r7_120)
    (row7_121 : LayerRow firstTest 2 shortElem5 bs7_121 r7_121)
    (row7_122 : LayerRow firstTest 2 shortElem5 bs7_122 r7_122)
    (row7_123 : LayerRow firstTest 2 shortElem5 bs7_123 r7_123)
    (row7_124 : LayerRow firstTest 2 shortElem5 bs7_124 r7_124)
    (row7_125 : LayerRow firstTest 2 shortElem5 bs7_125 r7_125)
    (row7_126 : LayerRow firstTest 2 shortElem5 bs7_126 r7_126)
    (row7_127 : LayerRow firstTest 2 shortElem5 bs7_127 r7_127)
    (row7_128 : LayerRow firstTest 2 shortElem5 bs7_128 r7_128)
    (row7_129 : LayerRow firstTest 2 shortElem5 bs7_129 r7_129)
    (row7_130 : LayerRow firstTest 2 shortElem5 bs7_130 r7_130)
    (row7_131 : LayerRow firstTest 2 shortElem5 bs7_131 r7_131)
    (row7_132 : LayerRow firstTest 2 shortElem5 bs7_132 r7_132)
    (row7_133 : LayerRow firstTest 2 shortElem5 bs7_133 r7_133)
    (row7_134 : LayerRow firstTest 2 shortElem5 bs7_134 r7_134)
    (row7_135 : LayerRow firstTest 2 shortElem5 bs7_135 r7_135)
    (row7_136 : LayerRow firstTest 2 shortElem5 bs7_136 r7_136)
    (row7_137 : LayerRow firstTest 2 shortElem5 bs7_137 r7_137)
    (row7_138 : LayerRow firstTest 2 shortElem5 bs7_138 r7_138)
    (row7_139 : LayerRow firstTest 2 shortElem5 bs7_139 r7_139)
    (row7_140 : LayerRow firstTest 2 shortElem5 bs7_140 r7_140)
    (row7_141 : LayerRow firstTest 2 shortElem5 bs7_141 r7_141)
    (row7_142 : LayerRow firstTest 2 shortElem5 bs7_142 r7_142)
    (row7_143 : LayerRow firstTest 2 shortElem5 bs7_143 r7_143)
    (row7_144 : LayerRow firstTest 2 shortElem5 bs7_144 r7_144)
    (row7_145 : LayerRow firstTest 2 shortElem5 bs7_145 r7_145)
    (row7_146 : LayerRow firstTest 2 shortElem5 bs7_146 r7_146)
    (row7_147 : LayerRow firstTest 2 shortElem5 bs7_147 r7_147)
    (row7_148 : LayerRow firstTest 2 shortElem5 bs7_148 r7_148)
    (row7_149 : LayerRow firstTest 2 shortElem5 bs7_149 r7_149)
    (row7_150 : LayerRow firstTest 2 shortElem5 bs7_150 r7_150)
 : LayerRows firstTest 2 shortElem5 bases7 final7 :=
  .cons row7_0 (
  .cons row7_1 (
  .cons row7_2 (
  .cons row7_3 (
  .cons row7_4 (
  .cons row7_5 (
  .cons row7_6 (
  .cons row7_7 (
  .cons row7_8 (
  .cons row7_9 (
  .cons row7_10 (
  .cons row7_11 (
  .cons row7_12 (
  .cons row7_13 (
  .cons row7_14 (
  .cons row7_15 (
  .cons row7_16 (
  .cons row7_17 (
  .cons row7_18 (
  .cons row7_19 (
  .cons row7_20 (
  .cons row7_21 (
  .cons row7_22 (
  .cons row7_23 (
  .cons row7_24 (
  .cons row7_25 (
  .cons row7_26 (
  .cons row7_27 (
  .cons row7_28 (
  .cons row7_29 (
  .cons row7_30 (
  .cons row7_31 (
  .cons row7_32 (
  .cons row7_33 (
  .cons row7_34 (
  .cons row7_35 (
  .cons row7_36 (
  .cons row7_37 (
  .cons row7_38 (
  .cons row7_39 (
  .cons row7_40 (
  .cons row7_41 (
  .cons row7_42 (
  .cons row7_43 (
  .cons row7_44 (
  .cons row7_45 (
  .cons row7_46 (
  .cons row7_47 (
  .cons row7_48 (
  .cons row7_49 (
  .cons row7_50 (
  .cons row7_51 (
  .cons row7_52 (
  .cons row7_53 (
  .cons row7_54 (
  .cons row7_55 (
  .cons row7_56 (
  .cons row7_57 (
  .cons row7_58 (
  .cons row7_59 (
  .cons row7_60 (
  .cons row7_61 (
  .cons row7_62 (
  .cons row7_63 (
  .cons row7_64 (
  .cons row7_65 (
  .cons row7_66 (
  .cons row7_67 (
  .cons row7_68 (
  .cons row7_69 (
  .cons row7_70 (
  .cons row7_71 (
  .cons row7_72 (
  .cons row7_73 (
  .cons row7_74 (
  .cons row7_75 (
  .cons row7_76 (
  .cons row7_77 (
  .cons row7_78 (
  .cons row7_79 (
  .cons row7_80 (
  .cons row7_81 (
  .cons row7_82 (
  .cons row7_83 (
  .cons row7_84 (
  .cons row7_85 (
  .cons row7_86 (
  .cons row7_87 (
  .cons row7_88 (
  .cons row7_89 (
  .cons row7_90 (
  .cons row7_91 (
  .cons row7_92 (
  .cons row7_93 (
  .cons row7_94 (
  .cons row7_95 (
  .cons row7_96 (
  .cons row7_97 (
  .cons row7_98 (
  .cons row7_99 (
  .cons row7_100 (
  .cons row7_101 (
  .cons row7_102 (
  .cons row7_103 (
  .cons row7_104 (
  .cons row7_105 (
  .cons row7_106 (
  .cons row7_107 (
  .cons row7_108 (
  .cons row7_109 (
  .cons row7_110 (
  .cons row7_111 (
  .cons row7_112 (
  .cons row7_113 (
  .cons row7_114 (
  .cons row7_115 (
  .cons row7_116 (
  .cons row7_117 (
  .cons row7_118 (
  .cons row7_119 (
  .cons row7_120 (
  .cons row7_121 (
  .cons row7_122 (
  .cons row7_123 (
  .cons row7_124 (
  .cons row7_125 (
  .cons row7_126 (
  .cons row7_127 (
  .cons row7_128 (
  .cons row7_129 (
  .cons row7_130 (
  .cons row7_131 (
  .cons row7_132 (
  .cons row7_133 (
  .cons row7_134 (
  .cons row7_135 (
  .cons row7_136 (
  .cons row7_137 (
  .cons row7_138 (
  .cons row7_139 (
  .cons row7_140 (
  .cons row7_141 (
  .cons row7_142 (
  .cons row7_143 (
  .cons row7_144 (
  .cons row7_145 (
  .cons row7_146 (
  .cons row7_147 (
  .cons row7_148 (
  .cons row7_149 (
  .cons row7_150 (
  .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem xor5 : ∀ i < 2 ^ shortElem5.length, ∀ j < 2 ^ shortElem5.length,
    mul shortElem5 i j = i ^^^ j := by
  have hall : ∀ i j : Fin 32, mul shortElem5 i.val j.val = i.val ^^^ j.val := by decide +kernel
  exact fun i hi j hj => hall ⟨i,hi⟩ ⟨j,hj⟩

theorem assembleApart
    (allRows : LayerRows firstTest 2 shortElem5 bases7 final7)
    (sig7_0 : qSignature 5 r7_0 = 1421815188240)
    (sig7_1 : qSignature 5 r7_1 = 474095105288)
    (sig7_2 : qSignature 5 r7_2 = 721617518856)
    (sig7_3 : qSignature 5 r7_3 = 474076983688)
    (sig7_4 : qSignature 5 r7_4 = 883535000204)
    (sig7_5 : qSignature 5 r7_5 = 820879175116)
    (sig7_6 : qSignature 5 r7_6 = 385859316292)
    (sig7_7 : qSignature 5 r7_7 = 327321126276)
    (sig7_8 : qSignature 5 r7_8 = 472120252472)
    (sig7_9 : qSignature 5 r7_9 = 531390672696)
    (sig7_10 : qSignature 5 r7_10 = 472115722072)
    (sig7_11 : qSignature 5 r7_11 = 633467899618)
    (sig7_12 : qSignature 5 r7_12 = 389755051454)
    (sig7_13 : qSignature 5 r7_13 = 2145271616852)
    (sig7_14 : qSignature 5 r7_14 = 888961861836)
    (sig7_15 : qSignature 5 r7_15 = 1396587202768)
    (sig7_16 : qSignature 5 r7_16 = 1354199958992)
    (sig7_17 : qSignature 5 r7_17 = 720702644616)
    (sig7_18 : qSignature 5 r7_18 = 881552950204)
    (sig7_19 : qSignature 5 r7_19 = 2088702605012)
    (sig7_20 : qSignature 5 r7_20 = 887250270476)
    (sig7_21 : qSignature 5 r7_21 = 1343482854592)
    (sig7_22 : qSignature 5 r7_22 = 737756741700)
    (sig7_23 : qSignature 5 r7_23 = 682785436280)
    (sig7_24 : qSignature 5 r7_24 = 879612404012)
    (sig7_25 : qSignature 5 r7_25 = 919652373484)
    (sig7_26 : qSignature 5 r7_26 = 879591652108)
    (sig7_27 : qSignature 5 r7_27 = 1703439610090)
    (sig7_28 : qSignature 5 r7_28 = 1094172151830)
    (sig7_29 : qSignature 5 r7_29 = 1348766501712)
    (sig7_30 : qSignature 5 r7_30 = 760483543042)
    (sig7_31 : qSignature 5 r7_31 = 883263764636)
    (sig7_32 : qSignature 5 r7_32 = 1089742910118)
    (sig7_33 : qSignature 5 r7_33 = 686928108462)
    (sig7_34 : qSignature 5 r7_34 = 757786672674)
    (sig7_35 : qSignature 5 r7_35 = 680847646328)
    (sig7_36 : qSignature 5 r7_36 = 1080529222230)
    (sig7_37 : qSignature 5 r7_37 = 875976133644)
    (sig7_38 : qSignature 5 r7_38 = 756102224626)
    (sig7_39 : qSignature 5 r7_39 = 880085141480)
    (sig7_40 : qSignature 5 r7_40 = 1086666665394)
    (sig7_41 : qSignature 5 r7_41 = 758748540142)
    (sig7_42 : qSignature 5 r7_42 = 1337809990764)
    (sig7_43 : qSignature 5 r7_43 = 881013959048)
    (sig7_44 : qSignature 5 r7_44 = 682174096868)
    (sig7_45 : qSignature 5 r7_45 = 630447989576)
    (sig7_46 : qSignature 5 r7_46 = 385850853956)
    (sig7_47 : qSignature 5 r7_47 = 385850328452)
    (sig7_48 : qSignature 5 r7_48 = 471439465220)
    (sig7_49 : qSignature 5 r7_49 = 385845834532)
    (sig7_50 : qSignature 5 r7_50 = 509300958126)
    (sig7_51 : qSignature 5 r7_51 = 509242553230)
    (sig7_52 : qSignature 5 r7_52 = 512031463322)
    (sig7_53 : qSignature 5 r7_53 = 340880325018)
    (sig7_54 : qSignature 5 r7_54 = 340819842810)
    (sig7_55 : qSignature 5 r7_55 = 385360921816)
    (sig7_56 : qSignature 5 r7_56 = 471047305560)
    (sig7_57 : qSignature 5 r7_57 = 385358806232)
    (sig7_58 : qSignature 5 r7_58 = 474067922888)
    (sig7_59 : qSignature 5 r7_59 = 818423547708)
    (sig7_60 : qSignature 5 r7_60 = 635695924498)
    (sig7_61 : qSignature 5 r7_61 = 818414113828)
    (sig7_62 : qSignature 5 r7_62 = 472111191672)
    (sig7_63 : qSignature 5 r7_63 = 531844040504)
    (sig7_64 : qSignature 5 r7_64 = 390145599822)
    (sig7_65 : qSignature 5 r7_65 = 472104619392)
    (sig7_66 : qSignature 5 r7_66 = 632472344218)
    (sig7_67 : qSignature 5 r7_67 = 632825041698)
    (sig7_68 : qSignature 5 r7_68 = 632707349394)
    (sig7_69 : qSignature 5 r7_69 = 471132826064)
    (sig7_70 : qSignature 5 r7_70 = 532082300312)
    (sig7_71 : qSignature 5 r7_71 = 814907970508)
    (sig7_72 : qSignature 5 r7_72 = 327096701220)
    (sig7_73 : qSignature 5 r7_73 = 471128295664)
    (sig7_74 : qSignature 5 r7_74 = 530864455928)
    (sig7_75 : qSignature 5 r7_75 = 633731687106)
    (sig7_76 : qSignature 5 r7_76 = 390143240814)
    (sig7_77 : qSignature 5 r7_77 = 471126291288)
    (sig7_78 : qSignature 5 r7_78 = 471617720540)
    (sig7_79 : qSignature 5 r7_79 = 632669506974)
    (sig7_80 : qSignature 5 r7_80 = 389768577834)
    (sig7_81 : qSignature 5 r7_81 = 631502071122)
    (sig7_82 : qSignature 5 r7_82 = 632842180098)
    (sig7_83 : qSignature 5 r7_83 = 631280477194)
    (sig7_84 : qSignature 5 r7_84 = 813357219776)
    (sig7_85 : qSignature 5 r7_85 = 471617254892)
    (sig7_86 : qSignature 5 r7_86 = 389746027134)
    (sig7_87 : qSignature 5 r7_87 = 389516852022)
    (sig7_88 : qSignature 5 r7_88 = 327021457368)
    (sig7_89 : qSignature 5 r7_89 = 470647447444)
    (sig7_90 : qSignature 5 r7_90 = 530726748836)
    (sig7_91 : qSignature 5 r7_91 = 470643382692)
    (sig7_92 : qSignature 5 r7_92 = 633044837994)
    (sig7_93 : qSignature 5 r7_93 = 632478664794)
    (sig7_94 : qSignature 5 r7_94 = 815342003352)
    (sig7_95 : qSignature 5 r7_95 = 531155208204)
    (sig7_96 : qSignature 5 r7_96 = 633050866570)
    (sig7_97 : qSignature 5 r7_97 = 471615455340)
    (sig7_98 : qSignature 5 r7_98 = 389631610238)
    (sig7_99 : qSignature 5 r7_99 = 389748283214)
    (sig7_100 : qSignature 5 r7_100 = 389397019998)
    (sig7_101 : qSignature 5 r7_101 = 326869301416)
    (sig7_102 : qSignature 5 r7_102 = 530815314468)
    (sig7_103 : qSignature 5 r7_103 = 389629251230)
    (sig7_104 : qSignature 5 r7_104 = 470645182244)
    (sig7_105 : qSignature 5 r7_105 = 630203674970)
    (sig7_106 : qSignature 5 r7_106 = 630538118602)
    (sig7_107 : qSignature 5 r7_107 = 1040334642230)
    (sig7_108 : qSignature 5 r7_108 = 1034191392230)
    (sig7_109 : qSignature 5 r7_109 = 1035698959346)
    (sig7_110 : qSignature 5 r7_110 = 462329841774)
    (sig7_111 : qSignature 5 r7_111 = 682570409218)
    (sig7_112 : qSignature 5 r7_112 = 632553380870)
    (sig7_113 : qSignature 5 r7_113 = 816031674776)
    (sig7_114 : qSignature 5 r7_114 = 531584471932)
    (sig7_115 : qSignature 5 r7_115 = 814738840100)
    (sig7_116 : qSignature 5 r7_116 = 1031084969046)
    (sig7_117 : qSignature 5 r7_117 = 633491840122)
    (sig7_118 : qSignature 5 r7_118 = 1032595872946)
    (sig7_119 : qSignature 5 r7_119 = 681506408798)
    (sig7_120 : qSignature 5 r7_120 = 815783192600)
    (sig7_121 : qSignature 5 r7_121 = 632663186398)
    (sig7_122 : qSignature 5 r7_122 = 462052051486)
    (sig7_123 : qSignature 5 r7_123 = 531035418468)
    (sig7_124 : qSignature 5 r7_124 = 631495750546)
    (sig7_125 : qSignature 5 r7_125 = 530781006008)
    (sig7_126 : qSignature 5 r7_126 = 461772803162)
    (sig7_127 : qSignature 5 r7_127 = 632212615870)
    (sig7_128 : qSignature 5 r7_128 = 630792296470)
    (sig7_129 : qSignature 5 r7_129 = 1031053507646)
    (sig7_130 : qSignature 5 r7_130 = 461696692390)
    (sig7_131 : qSignature 5 r7_131 = 631730755722)
    (sig7_132 : qSignature 5 r7_132 = 679704618146)
    (sig7_133 : qSignature 5 r7_133 = 813446005424)
    (sig7_134 : qSignature 5 r7_134 = 530839358692)
    (sig7_135 : qSignature 5 r7_135 = 531388412156)
    (sig7_136 : qSignature 5 r7_136 = 631620950194)
    (sig7_137 : qSignature 5 r7_137 = 461635555518)
    (sig7_138 : qSignature 5 r7_138 = 530614198836)
    (sig7_139 : qSignature 5 r7_139 = 389766321754)
    (sig7_140 : qSignature 5 r7_140 = 270000535898)
    (sig7_141 : qSignature 5 r7_141 = 389395943422)
    (sig7_142 : qSignature 5 r7_142 = 326874201688)
    (sig7_143 : qSignature 5 r7_143 = 389743771054)
    (sig7_144 : qSignature 5 r7_144 = 269996989226)
    (sig7_145 : qSignature 5 r7_145 = 389514595942)
    (sig7_146 : qSignature 5 r7_146 = 326904344568)
    (sig7_147 : qSignature 5 r7_147 = 389628174654)
    (sig7_148 : qSignature 5 r7_148 = 471608939060)
    (sig7_149 : qSignature 5 r7_149 = 471126030464)
    (sig7_150 : qSignature 5 r7_150 = 470643121868)
 : final7.Pairwise Apart := by
  obtain ⟨H,_,us,hu⟩ := shortElem5_realizes
  refine allRows.squareApart hu hu.shortElem5_shape shortReady5 (by decide +kernel) xor5 ?_
  change (final7.map (qSignature 5)).Nodup
  simp only [final7, List.map_cons, List.map_nil, sig7_0, sig7_1, sig7_2, sig7_3, sig7_4, sig7_5, sig7_6, sig7_7, sig7_8, sig7_9, sig7_10, sig7_11, sig7_12, sig7_13, sig7_14, sig7_15, sig7_16, sig7_17, sig7_18, sig7_19, sig7_20, sig7_21, sig7_22, sig7_23, sig7_24, sig7_25, sig7_26, sig7_27, sig7_28, sig7_29, sig7_30, sig7_31, sig7_32, sig7_33, sig7_34, sig7_35, sig7_36, sig7_37, sig7_38, sig7_39, sig7_40, sig7_41, sig7_42, sig7_43, sig7_44, sig7_45, sig7_46, sig7_47, sig7_48, sig7_49, sig7_50, sig7_51, sig7_52, sig7_53, sig7_54, sig7_55, sig7_56, sig7_57, sig7_58, sig7_59, sig7_60, sig7_61, sig7_62, sig7_63, sig7_64, sig7_65, sig7_66, sig7_67, sig7_68, sig7_69, sig7_70, sig7_71, sig7_72, sig7_73, sig7_74, sig7_75, sig7_76, sig7_77, sig7_78, sig7_79, sig7_80, sig7_81, sig7_82, sig7_83, sig7_84, sig7_85, sig7_86, sig7_87, sig7_88, sig7_89, sig7_90, sig7_91, sig7_92, sig7_93, sig7_94, sig7_95, sig7_96, sig7_97, sig7_98, sig7_99, sig7_100, sig7_101, sig7_102, sig7_103, sig7_104, sig7_105, sig7_106, sig7_107, sig7_108, sig7_109, sig7_110, sig7_111, sig7_112, sig7_113, sig7_114, sig7_115, sig7_116, sig7_117, sig7_118, sig7_119, sig7_120, sig7_121, sig7_122, sig7_123, sig7_124, sig7_125, sig7_126, sig7_127, sig7_128, sig7_129, sig7_130, sig7_131, sig7_132, sig7_133, sig7_134, sig7_135, sig7_136, sig7_137, sig7_138, sig7_139, sig7_140, sig7_141, sig7_142, sig7_143, sig7_144, sig7_145, sig7_146, sig7_147, sig7_148, sig7_149, sig7_150]
  decide +kernel
theorem assembleStage
    (allRows : LayerRows firstTest 2 shortElem5 bases7 final7)
    (coverage7 : FlagCoverAt [5] 2 shortElem5 bases7)
 : Stage [5,2] (growsLayer 5 2) final7 where
  cover := by
    intro G _ _ hg
    have hg' : HasShape G ([5] ++ [2]) := hg
    obtain ⟨rs,hm,hc⟩ := shortStage5.cover _ hg'.layer_parent
    have he : rs = shortElem5 := List.mem_singleton.mp hm
    subst rs
    obtain ⟨b,hb,hb'⟩ := coverage7 hg' hc
    obtain ⟨ss,hs,row⟩ := allRows.forward hb
    exact ⟨ss,hs,code_of_basis marked5 shortReady5 (by decide) row hg' hb'⟩
  ready := by
    intro s hs
    obtain ⟨_,_,row⟩ := allRows.backward hs
    exact row.next_ready marked5 shortReady5 (by decide)
  sound := by
    intro s hs
    obtain ⟨_,_,row⟩ := allRows.backward hs
    obtain ⟨H,_,hh,xs,hp⟩ := marked5.sound
    exact row.sound hp hh (by decide) shortReady5

theorem assembleEight
    (stage7 : Stage [5,2] (growsLayer 5 2) final7) (apart7 : final7.Pairwise Apart)
    (empty7_3 : Piece [5,2] 2 r7_3 [])
    (empty7_5 : Piece [5,2] 2 r7_5 [])
    (empty7_6 : Piece [5,2] 2 r7_6 [])
    (empty7_7 : Piece [5,2] 2 r7_7 [])
    (empty7_8 : Piece [5,2] 2 r7_8 [])
    (empty7_9 : Piece [5,2] 2 r7_9 [])
    (empty7_10 : Piece [5,2] 2 r7_10 [])
    (empty7_11 : Piece [5,2] 2 r7_11 [])
    (empty7_12 : Piece [5,2] 2 r7_12 [])
    (empty7_14 : Piece [5,2] 2 r7_14 [])
    (empty7_16 : Piece [5,2] 2 r7_16 [])
    (empty7_17 : Piece [5,2] 2 r7_17 [])
    (empty7_18 : Piece [5,2] 2 r7_18 [])
    (empty7_20 : Piece [5,2] 2 r7_20 [])
    (empty7_21 : Piece [5,2] 2 r7_21 [])
    (empty7_22 : Piece [5,2] 2 r7_22 [])
    (empty7_23 : Piece [5,2] 2 r7_23 [])
    (empty7_24 : Piece [5,2] 2 r7_24 [])
    (empty7_25 : Piece [5,2] 2 r7_25 [])
    (empty7_26 : Piece [5,2] 2 r7_26 [])
    (empty7_28 : Piece [5,2] 2 r7_28 [])
    (empty7_29 : Piece [5,2] 2 r7_29 [])
    (empty7_30 : Piece [5,2] 2 r7_30 [])
    (empty7_31 : Piece [5,2] 2 r7_31 [])
    (empty7_32 : Piece [5,2] 2 r7_32 [])
    (empty7_33 : Piece [5,2] 2 r7_33 [])
    (empty7_34 : Piece [5,2] 2 r7_34 [])
    (empty7_35 : Piece [5,2] 2 r7_35 [])
    (empty7_36 : Piece [5,2] 2 r7_36 [])
    (empty7_37 : Piece [5,2] 2 r7_37 [])
    (empty7_38 : Piece [5,2] 2 r7_38 [])
    (empty7_39 : Piece [5,2] 2 r7_39 [])
    (empty7_40 : Piece [5,2] 2 r7_40 [])
    (empty7_41 : Piece [5,2] 2 r7_41 [])
    (empty7_42 : Piece [5,2] 2 r7_42 [])
    (empty7_43 : Piece [5,2] 2 r7_43 [])
    (empty7_44 : Piece [5,2] 2 r7_44 [])
    (empty7_45 : Piece [5,2] 2 r7_45 [])
    (empty7_46 : Piece [5,2] 2 r7_46 [])
    (empty7_47 : Piece [5,2] 2 r7_47 [])
    (empty7_48 : Piece [5,2] 2 r7_48 [])
    (empty7_49 : Piece [5,2] 2 r7_49 [])
    (empty7_50 : Piece [5,2] 2 r7_50 [])
    (empty7_51 : Piece [5,2] 2 r7_51 [])
    (empty7_52 : Piece [5,2] 2 r7_52 [])
    (empty7_53 : Piece [5,2] 2 r7_53 [])
    (empty7_54 : Piece [5,2] 2 r7_54 [])
    (empty7_55 : Piece [5,2] 2 r7_55 [])
    (empty7_56 : Piece [5,2] 2 r7_56 [])
    (empty7_57 : Piece [5,2] 2 r7_57 [])
    (empty7_58 : Piece [5,2] 2 r7_58 [])
    (empty7_59 : Piece [5,2] 2 r7_59 [])
    (empty7_60 : Piece [5,2] 2 r7_60 [])
    (empty7_61 : Piece [5,2] 2 r7_61 [])
    (empty7_62 : Piece [5,2] 2 r7_62 [])
    (empty7_63 : Piece [5,2] 2 r7_63 [])
    (empty7_64 : Piece [5,2] 2 r7_64 [])
    (empty7_65 : Piece [5,2] 2 r7_65 [])
    (empty7_66 : Piece [5,2] 2 r7_66 [])
    (empty7_67 : Piece [5,2] 2 r7_67 [])
    (empty7_68 : Piece [5,2] 2 r7_68 [])
    (empty7_69 : Piece [5,2] 2 r7_69 [])
    (empty7_70 : Piece [5,2] 2 r7_70 [])
    (empty7_71 : Piece [5,2] 2 r7_71 [])
    (empty7_72 : Piece [5,2] 2 r7_72 [])
    (empty7_73 : Piece [5,2] 2 r7_73 [])
    (empty7_74 : Piece [5,2] 2 r7_74 [])
    (empty7_75 : Piece [5,2] 2 r7_75 [])
    (empty7_76 : Piece [5,2] 2 r7_76 [])
    (empty7_77 : Piece [5,2] 2 r7_77 [])
    (empty7_78 : Piece [5,2] 2 r7_78 [])
    (empty7_79 : Piece [5,2] 2 r7_79 [])
    (empty7_80 : Piece [5,2] 2 r7_80 [])
    (empty7_81 : Piece [5,2] 2 r7_81 [])
    (empty7_82 : Piece [5,2] 2 r7_82 [])
    (empty7_83 : Piece [5,2] 2 r7_83 [])
    (empty7_84 : Piece [5,2] 2 r7_84 [])
    (empty7_85 : Piece [5,2] 2 r7_85 [])
    (empty7_86 : Piece [5,2] 2 r7_86 [])
    (empty7_87 : Piece [5,2] 2 r7_87 [])
    (empty7_88 : Piece [5,2] 2 r7_88 [])
    (empty7_89 : Piece [5,2] 2 r7_89 [])
    (empty7_90 : Piece [5,2] 2 r7_90 [])
    (empty7_91 : Piece [5,2] 2 r7_91 [])
    (empty7_92 : Piece [5,2] 2 r7_92 [])
    (empty7_93 : Piece [5,2] 2 r7_93 [])
    (empty7_94 : Piece [5,2] 2 r7_94 [])
    (empty7_95 : Piece [5,2] 2 r7_95 [])
    (empty7_96 : Piece [5,2] 2 r7_96 [])
    (empty7_97 : Piece [5,2] 2 r7_97 [])
    (empty7_98 : Piece [5,2] 2 r7_98 [])
    (empty7_99 : Piece [5,2] 2 r7_99 [])
    (empty7_100 : Piece [5,2] 2 r7_100 [])
    (empty7_101 : Piece [5,2] 2 r7_101 [])
    (empty7_102 : Piece [5,2] 2 r7_102 [])
    (empty7_103 : Piece [5,2] 2 r7_103 [])
    (empty7_104 : Piece [5,2] 2 r7_104 [])
    (empty7_105 : Piece [5,2] 2 r7_105 [])
    (empty7_106 : Piece [5,2] 2 r7_106 [])
    (empty7_107 : Piece [5,2] 2 r7_107 [])
    (empty7_108 : Piece [5,2] 2 r7_108 [])
    (empty7_109 : Piece [5,2] 2 r7_109 [])
    (empty7_110 : Piece [5,2] 2 r7_110 [])
    (empty7_111 : Piece [5,2] 2 r7_111 [])
    (empty7_112 : Piece [5,2] 2 r7_112 [])
    (empty7_113 : Piece [5,2] 2 r7_113 [])
    (empty7_114 : Piece [5,2] 2 r7_114 [])
    (empty7_115 : Piece [5,2] 2 r7_115 [])
    (empty7_116 : Piece [5,2] 2 r7_116 [])
    (empty7_117 : Piece [5,2] 2 r7_117 [])
    (empty7_118 : Piece [5,2] 2 r7_118 [])
    (empty7_119 : Piece [5,2] 2 r7_119 [])
    (empty7_120 : Piece [5,2] 2 r7_120 [])
    (empty7_121 : Piece [5,2] 2 r7_121 [])
    (empty7_122 : Piece [5,2] 2 r7_122 [])
    (empty7_123 : Piece [5,2] 2 r7_123 [])
    (empty7_124 : Piece [5,2] 2 r7_124 [])
    (empty7_125 : Piece [5,2] 2 r7_125 [])
    (empty7_126 : Piece [5,2] 2 r7_126 [])
    (empty7_127 : Piece [5,2] 2 r7_127 [])
    (empty7_128 : Piece [5,2] 2 r7_128 [])
    (empty7_129 : Piece [5,2] 2 r7_129 [])
    (empty7_130 : Piece [5,2] 2 r7_130 [])
    (empty7_131 : Piece [5,2] 2 r7_131 [])
    (empty7_132 : Piece [5,2] 2 r7_132 [])
    (empty7_133 : Piece [5,2] 2 r7_133 [])
    (empty7_134 : Piece [5,2] 2 r7_134 [])
    (empty7_135 : Piece [5,2] 2 r7_135 [])
    (empty7_136 : Piece [5,2] 2 r7_136 [])
    (empty7_137 : Piece [5,2] 2 r7_137 [])
    (empty7_138 : Piece [5,2] 2 r7_138 [])
    (empty7_139 : Piece [5,2] 2 r7_139 [])
    (empty7_140 : Piece [5,2] 2 r7_140 [])
    (empty7_141 : Piece [5,2] 2 r7_141 [])
    (empty7_142 : Piece [5,2] 2 r7_142 [])
    (empty7_143 : Piece [5,2] 2 r7_143 [])
    (empty7_144 : Piece [5,2] 2 r7_144 [])
    (empty7_145 : Piece [5,2] 2 r7_145 [])
    (empty7_146 : Piece [5,2] 2 r7_146 [])
    (empty7_147 : Piece [5,2] 2 r7_147 [])
    (empty7_148 : Piece [5,2] 2 r7_148 [])
    (empty7_149 : Piece [5,2] 2 r7_149 [])
    (empty7_150 : Piece [5,2] 2 r7_150 [])
    {ks0 ks1 ks2 ks4 ks13 ks15 ks19 ks27 : List Code}
    (h0 : Piece [5,2] 2 r7_0 ks0)
    (h1 : Piece [5,2] 2 r7_1 ks1)
    (h2 : Piece [5,2] 2 r7_2 ks2)
    (h4 : Piece [5,2] 2 r7_4 ks4)
    (h13 : Piece [5,2] 2 r7_13 ks13)
    (h15 : Piece [5,2] 2 r7_15 ks15)
    (h19 : Piece [5,2] 2 r7_19 ks19)
    (h27 : Piece [5,2] 2 r7_27 ks27)
    : Stage [5,2,2] (growsLayer 7 2) (((((ks0 ++ ks1) ++ ks2) ++ ks4) ++ (ks13 ++ ks15)) ++ (ks19 ++ ks27)) ∧ (((((ks0 ++ ks1) ++ ks2) ++ ks4) ++ (ks13 ++ ks15)) ++ (ks19 ++ ks27)).Pairwise Apart := by
  have h : PieceRun [5,2] 2 final7 (((((ks0 ++ ks1) ++ ks2) ++ ks4) ++ (ks13 ++ ks15)) ++ (ks19 ++ ks27)) := by
    have hh := (PieceRun.endNext (PieceRun.endNext (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.append (PieceRun.singleNext h0) (PieceRun.singleNext h1)) (PieceRun.endNext (PieceRun.singleNext h2) (PieceRun.singleNext empty7_3))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext h4) (PieceRun.singleNext empty7_5)) (PieceRun.endNext (PieceRun.singleNext empty7_6) (PieceRun.endNext (PieceRun.singleNext empty7_7) (PieceRun.singleNext empty7_8))))) (PieceRun.append (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_9) (PieceRun.singleNext empty7_10)) (PieceRun.endNext (PieceRun.singleNext empty7_11) (PieceRun.singleNext empty7_12))) (PieceRun.append (PieceRun.endNext (PieceRun.singleNext h13) (PieceRun.singleNext empty7_14)) (PieceRun.endNext (PieceRun.singleNext h15) (PieceRun.endNext (PieceRun.singleNext empty7_16) (PieceRun.singleNext empty7_17)))))) (PieceRun.append (PieceRun.endNext (PieceRun.endNext (PieceRun.append (PieceRun.singleNext empty7_18) (PieceRun.singleNext h19)) (PieceRun.endNext (PieceRun.singleNext empty7_20) (PieceRun.singleNext empty7_21))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_22) (PieceRun.singleNext empty7_23)) (PieceRun.endNext (PieceRun.singleNext empty7_24) (PieceRun.endNext (PieceRun.singleNext empty7_25) (PieceRun.singleNext empty7_26))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext h27) (PieceRun.singleNext empty7_28)) (PieceRun.endNext (PieceRun.singleNext empty7_29) (PieceRun.endNext (PieceRun.singleNext empty7_30) (PieceRun.singleNext empty7_31)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_32) (PieceRun.singleNext empty7_33)) (PieceRun.endNext (PieceRun.singleNext empty7_34) (PieceRun.endNext (PieceRun.singleNext empty7_35) (PieceRun.singleNext empty7_36))))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_37) (PieceRun.singleNext empty7_38)) (PieceRun.endNext (PieceRun.singleNext empty7_39) (PieceRun.singleNext empty7_40))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_41) (PieceRun.singleNext empty7_42)) (PieceRun.endNext (PieceRun.singleNext empty7_43) (PieceRun.endNext (PieceRun.singleNext empty7_44) (PieceRun.singleNext empty7_45))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_46) (PieceRun.singleNext empty7_47)) (PieceRun.endNext (PieceRun.singleNext empty7_48) (PieceRun.endNext (PieceRun.singleNext empty7_49) (PieceRun.singleNext empty7_50)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_51) (PieceRun.singleNext empty7_52)) (PieceRun.endNext (PieceRun.singleNext empty7_53) (PieceRun.endNext (PieceRun.singleNext empty7_54) (PieceRun.singleNext empty7_55)))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_56) (PieceRun.singleNext empty7_57)) (PieceRun.endNext (PieceRun.singleNext empty7_58) (PieceRun.singleNext empty7_59))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_60) (PieceRun.singleNext empty7_61)) (PieceRun.endNext (PieceRun.singleNext empty7_62) (PieceRun.endNext (PieceRun.singleNext empty7_63) (PieceRun.singleNext empty7_64))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_65) (PieceRun.singleNext empty7_66)) (PieceRun.endNext (PieceRun.singleNext empty7_67) (PieceRun.endNext (PieceRun.singleNext empty7_68) (PieceRun.singleNext empty7_69)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_70) (PieceRun.singleNext empty7_71)) (PieceRun.endNext (PieceRun.singleNext empty7_72) (PieceRun.endNext (PieceRun.singleNext empty7_73) (PieceRun.singleNext empty7_74)))))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_75) (PieceRun.singleNext empty7_76)) (PieceRun.endNext (PieceRun.singleNext empty7_77) (PieceRun.singleNext empty7_78))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_79) (PieceRun.singleNext empty7_80)) (PieceRun.endNext (PieceRun.singleNext empty7_81) (PieceRun.endNext (PieceRun.singleNext empty7_82) (PieceRun.singleNext empty7_83))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_84) (PieceRun.singleNext empty7_85)) (PieceRun.endNext (PieceRun.singleNext empty7_86) (PieceRun.endNext (PieceRun.singleNext empty7_87) (PieceRun.singleNext empty7_88)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_89) (PieceRun.singleNext empty7_90)) (PieceRun.endNext (PieceRun.singleNext empty7_91) (PieceRun.endNext (PieceRun.singleNext empty7_92) (PieceRun.singleNext empty7_93)))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_94) (PieceRun.singleNext empty7_95)) (PieceRun.endNext (PieceRun.singleNext empty7_96) (PieceRun.singleNext empty7_97))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_98) (PieceRun.singleNext empty7_99)) (PieceRun.endNext (PieceRun.singleNext empty7_100) (PieceRun.endNext (PieceRun.singleNext empty7_101) (PieceRun.singleNext empty7_102))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_103) (PieceRun.singleNext empty7_104)) (PieceRun.endNext (PieceRun.singleNext empty7_105) (PieceRun.endNext (PieceRun.singleNext empty7_106) (PieceRun.singleNext empty7_107)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_108) (PieceRun.singleNext empty7_109)) (PieceRun.endNext (PieceRun.singleNext empty7_110) (PieceRun.endNext (PieceRun.singleNext empty7_111) (PieceRun.singleNext empty7_112))))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_113) (PieceRun.singleNext empty7_114)) (PieceRun.endNext (PieceRun.singleNext empty7_115) (PieceRun.singleNext empty7_116))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_117) (PieceRun.singleNext empty7_118)) (PieceRun.endNext (PieceRun.singleNext empty7_119) (PieceRun.endNext (PieceRun.singleNext empty7_120) (PieceRun.singleNext empty7_121))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_122) (PieceRun.singleNext empty7_123)) (PieceRun.endNext (PieceRun.singleNext empty7_124) (PieceRun.endNext (PieceRun.singleNext empty7_125) (PieceRun.singleNext empty7_126)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_127) (PieceRun.singleNext empty7_128)) (PieceRun.endNext (PieceRun.singleNext empty7_129) (PieceRun.endNext (PieceRun.singleNext empty7_130) (PieceRun.singleNext empty7_131)))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_132) (PieceRun.singleNext empty7_133)) (PieceRun.endNext (PieceRun.singleNext empty7_134) (PieceRun.singleNext empty7_135))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_136) (PieceRun.singleNext empty7_137)) (PieceRun.endNext (PieceRun.singleNext empty7_138) (PieceRun.endNext (PieceRun.singleNext empty7_139) (PieceRun.singleNext empty7_140))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_141) (PieceRun.singleNext empty7_142)) (PieceRun.endNext (PieceRun.singleNext empty7_143) (PieceRun.endNext (PieceRun.singleNext empty7_144) (PieceRun.singleNext empty7_145)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty7_146) (PieceRun.singleNext empty7_147)) (PieceRun.endNext (PieceRun.singleNext empty7_148) (PieceRun.endNext (PieceRun.singleNext empty7_149) (PieceRun.singleNext empty7_150)))))))))
    exact hh
  exact h.total stage7 apart7
#print axioms assembleCover
#print axioms assembleRows
#print axioms assembleApart
#print axioms assembleStage
#print axioms assembleEight

end Gruppen2048.PC.ShortNextV
