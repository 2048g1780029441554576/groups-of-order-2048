module

public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVActs
public import Gruppen2048.ShortNextVPivots

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

def begin5_1 : List ℕ := [1]
def begin5_2 : List ℕ := [2]
def begin5_35 : List ℕ := [35]
def begin5_36 : List ℕ := [36]
def begin5_72 : List ℕ := [72]
def begin5_616 : List ℕ := [616]
def begin5_656 : List ℕ := [656]

def starts : List (List ℕ) := [[1], [2], [35], [36], [72], [616], [656]]
def tree1 : BasisTree := (.fork (.fork (.leaf begin5_1) (.fork (.leaf begin5_2) (.leaf begin5_35))) (.fork (.fork (.leaf begin5_36) (.leaf begin5_72)) (.fork (.leaf begin5_616) (.leaf begin5_656))))
def tree2 : BasisTree := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf bs7_0) (.leaf bs7_1)) (.fork (.leaf bs7_2) (.leaf bs7_3))) (.fork (.fork (.leaf bs7_4) (.leaf bs7_5)) (.fork (.leaf bs7_6) (.fork (.leaf bs7_7) (.leaf bs7_8))))) (.fork (.fork (.fork (.leaf bs7_9) (.leaf bs7_10)) (.fork (.leaf bs7_11) (.leaf bs7_12))) (.fork (.fork (.leaf bs7_13) (.leaf bs7_14)) (.fork (.leaf bs7_15) (.fork (.leaf bs7_16) (.leaf bs7_17)))))) (.fork (.fork (.fork (.fork (.leaf bs7_18) (.leaf bs7_19)) (.fork (.leaf bs7_20) (.leaf bs7_21))) (.fork (.fork (.leaf bs7_22) (.leaf bs7_23)) (.fork (.leaf bs7_24) (.fork (.leaf bs7_25) (.leaf bs7_26))))) (.fork (.fork (.fork (.leaf bs7_27) (.leaf bs7_28)) (.fork (.leaf bs7_29) (.fork (.leaf bs7_30) (.leaf bs7_31)))) (.fork (.fork (.leaf bs7_32) (.leaf bs7_33)) (.fork (.leaf bs7_34) (.fork (.leaf bs7_35) (.leaf bs7_36))))))) (.fork (.fork (.fork (.fork (.fork (.leaf bs7_37) (.leaf bs7_38)) (.fork (.leaf bs7_39) (.leaf bs7_40))) (.fork (.fork (.leaf bs7_41) (.leaf bs7_42)) (.fork (.leaf bs7_43) (.fork (.leaf bs7_44) (.leaf bs7_45))))) (.fork (.fork (.fork (.leaf bs7_46) (.leaf bs7_47)) (.fork (.leaf bs7_48) (.fork (.leaf bs7_49) (.leaf bs7_50)))) (.fork (.fork (.leaf bs7_51) (.leaf bs7_52)) (.fork (.leaf bs7_53) (.fork (.leaf bs7_54) (.leaf bs7_55)))))) (.fork (.fork (.fork (.fork (.leaf bs7_56) (.leaf bs7_57)) (.fork (.leaf bs7_58) (.leaf bs7_59))) (.fork (.fork (.leaf bs7_60) (.leaf bs7_61)) (.fork (.leaf bs7_62) (.fork (.leaf bs7_63) (.leaf bs7_64))))) (.fork (.fork (.fork (.leaf bs7_65) (.leaf bs7_66)) (.fork (.leaf bs7_67) (.fork (.leaf bs7_68) (.leaf bs7_69)))) (.fork (.fork (.leaf bs7_70) (.leaf bs7_71)) (.fork (.leaf bs7_72) (.fork (.leaf bs7_73) (.leaf bs7_74)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf bs7_75) (.leaf bs7_76)) (.fork (.leaf bs7_77) (.leaf bs7_78))) (.fork (.fork (.leaf bs7_79) (.leaf bs7_80)) (.fork (.leaf bs7_81) (.fork (.leaf bs7_82) (.leaf bs7_83))))) (.fork (.fork (.fork (.leaf bs7_84) (.leaf bs7_85)) (.fork (.leaf bs7_86) (.fork (.leaf bs7_87) (.leaf bs7_88)))) (.fork (.fork (.leaf bs7_89) (.leaf bs7_90)) (.fork (.leaf bs7_91) (.fork (.leaf bs7_92) (.leaf bs7_93)))))) (.fork (.fork (.fork (.fork (.leaf bs7_94) (.leaf bs7_95)) (.fork (.leaf bs7_96) (.leaf bs7_97))) (.fork (.fork (.leaf bs7_98) (.leaf bs7_99)) (.fork (.leaf bs7_100) (.fork (.leaf bs7_101) (.leaf bs7_102))))) (.fork (.fork (.fork (.leaf bs7_103) (.leaf bs7_104)) (.fork (.leaf bs7_105) (.fork (.leaf bs7_106) (.leaf bs7_107)))) (.fork (.fork (.leaf bs7_108) (.leaf bs7_109)) (.fork (.leaf bs7_110) (.fork (.leaf bs7_111) (.leaf bs7_112))))))) (.fork (.fork (.fork (.fork (.fork (.leaf bs7_113) (.leaf bs7_114)) (.fork (.leaf bs7_115) (.leaf bs7_116))) (.fork (.fork (.leaf bs7_117) (.leaf bs7_118)) (.fork (.leaf bs7_119) (.fork (.leaf bs7_120) (.leaf bs7_121))))) (.fork (.fork (.fork (.leaf bs7_122) (.leaf bs7_123)) (.fork (.leaf bs7_124) (.fork (.leaf bs7_125) (.leaf bs7_126)))) (.fork (.fork (.leaf bs7_127) (.leaf bs7_128)) (.fork (.leaf bs7_129) (.fork (.leaf bs7_130) (.leaf bs7_131)))))) (.fork (.fork (.fork (.fork (.leaf bs7_132) (.leaf bs7_133)) (.fork (.leaf bs7_134) (.leaf bs7_135))) (.fork (.fork (.leaf bs7_136) (.leaf bs7_137)) (.fork (.leaf bs7_138) (.fork (.leaf bs7_139) (.leaf bs7_140))))) (.fork (.fork (.fork (.leaf bs7_141) (.leaf bs7_142)) (.fork (.leaf bs7_143) (.fork (.leaf bs7_144) (.leaf bs7_145)))) (.fork (.fork (.leaf bs7_146) (.leaf bs7_147)) (.fork (.leaf bs7_148) (.fork (.leaf bs7_149) (.leaf bs7_150)))))))))

theorem head_ok : tree1.rows = starts := by decide +kernel
theorem tree_ok : tree2.rows = bases7 := by decide +kernel

end Gruppen2048.PC.ShortNextV
