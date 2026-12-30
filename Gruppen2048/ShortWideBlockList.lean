module

public import Gruppen2048.ShortWideBlockPart0
public import Gruppen2048.ShortWideBlockPart1
public import Gruppen2048.ShortWideBlockPart2
public import Gruppen2048.ShortWideBlockPart3
public import Gruppen2048.ShortWideBlockPart4
public import Gruppen2048.ShortWideBlockPart5
public import Gruppen2048.ShortWideBlockPart6

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeFourTwoOne

open Mark TwoTwoThree ThreeFourTwo ThreeFour

set_option maxHeartbeats 320000000
set_option maxRecDepth 100000

theorem final_eq : final9 =
    atom9_0 ++
    atom9_1 ++
    atom9_2 ++
    atom9_3 ++
    atom9_4 ++
    atom9_5 ++
    atom9_6 ++
    atom9_7 ++
    atom9_8 ++
    atom9_9 ++
    atom9_10 ++
    atom9_11 ++
    atom9_12 ++
    atom9_13 ++
    atom9_14 ++
    atom9_15 ++
    atom9_16 ++
    atom9_17 ++
    atom9_18 ++
    atom9_19 ++
    atom9_20 ++
    atom9_21 ++
    atom9_22 ++
    atom9_23 ++
    atom9_24 ++
    atom9_25 ++
    atom9_26 ++
    atom9_27 ++
    atom9_28 ++
    atom9_29 ++
    atom9_30 ++
    atom9_31 ++
    atom9_32 ++
    atom9_33 ++
    atom9_34 ++
    atom9_35 ++
    atom9_36 ++
    atom9_37 ++
    atom9_38 ++
    atom9_39 ++
    atom9_40 ++
    atom9_41 ++
    atom9_42 ++
    atom9_43 ++
    atom9_44 ++
    (atom9_45 ++ atom9_46) ++
    atom9_47 ++
    atom9_48 ++
    atom9_49 ++
    atom9_50 ++
    atom9_51 ++
    atom9_52 ++
    atom9_53 ++
    atom9_54 ++
    atom9_55 ++
    atom9_56 ++
    atom9_57 ++
    atom9_58 ++
    atom9_59 ++
    atom9_60 ++
    atom9_61 ++
    atom9_62 ++
    atom9_63 ++
    atom9_64 ++
    atom9_65 ++
    atom9_66 ++
    (atom9_67 ++ atom9_68) ++
    atom9_69 ++
    atom9_70 ++
    atom9_71 ++
    atom9_72 ++
    atom9_73 ++
    atom9_74 ++
    atom9_75 ++
    atom9_76 ++
    (atom9_77 ++ atom9_78) ++
    atom9_79 ++
    atom9_80 ++
    atom9_81 ++
    atom9_82 ++
    atom9_83 ++
    atom9_84 ++
    atom9_85 ++
    atom9_86 ++
    (atom9_87 ++ atom9_88) ++
    atom9_89 ++
    atom9_90 ++
    atom9_91 ++
    atom9_92 ++
    atom9_93 ++
    atom9_94 ++
    atom9_95 ++
    atom9_96 ++
    atom9_97 ++
    atom9_98 ++
    atom9_99 ++
    atom9_100 ++
    atom9_101 ++
    atom9_102 ++
    atom9_103 ++
    atom9_104 ++
    atom9_105 ++
    (atom9_106 ++ atom9_107) ++
    atom9_108 ++
    atom9_109 ++
    atom9_110 ++
    atom9_111 ++
    atom9_112 ++
    atom9_113 ++
    atom9_114 ++
    atom9_115 ++
    atom9_116 ++
    atom9_117 ++
    atom9_118 ++
    atom9_119 ++
    atom9_120 ++
    atom9_121 ++
    atom9_122 ++
    atom9_123 ++
    atom9_124 ++
    atom9_125 ++
    atom9_126 ++
    atom9_127 ++
    atom9_128 ++
    atom9_129 ++
    atom9_130 ++
    atom9_131 ++
    atom9_132 ++
    atom9_133 ++
    atom9_134 ++
    atom9_135 ++
    atom9_136 ++
    atom9_137 ++
    atom9_138 ++
    atom9_139 ++
    atom9_140 ++
    atom9_141 ++
    atom9_142 ++
    atom9_143 ++
    atom9_144 ++
    atom9_145 ++
    atom9_146 ++
    atom9_147 ++
    atom9_148 ++
    atom9_149 ++
    atom9_150 ++
    atom9_151 ++
    atom9_152 ++
    atom9_153 ++
    (atom9_154 ++ atom9_155) ++
    atom9_156 ++
    atom9_157 ++
    atom9_158 ++
    atom9_159 ++
    atom9_160 ++
    atom9_161 ++
    atom9_162 ++
    atom9_163 ++
    atom9_164 ++
    atom9_165 ++
    (atom9_166 ++ atom9_167) ++
    atom9_168 ++
    atom9_169 ++
    atom9_170 ++
    atom9_171 ++
    (atom9_172 ++ atom9_173) ++
    atom9_174 ++
    atom9_175 ++
    atom9_176 ++
    atom9_177 ++
    atom9_178 ++
    (atom9_179 ++ atom9_180) ++
    atom9_181 ++
    atom9_182 ++
    atom9_183 ++
    atom9_184 ++
    atom9_185 ++
    atom9_186 ++
    atom9_187 ++
    (atom9_188 ++ atom9_189) ++
    atom9_190 ++
    atom9_191 ++
    atom9_192 ++
    (atom9_193 ++ atom9_194) ++
    atom9_195 ++
    atom9_196 ++
    atom9_197 ++
    atom9_198 ++
    atom9_199 ++
    atom9_200 ++
    atom9_201 ++
    atom9_202 ++
    atom9_203 ++
    atom9_204 ++
    atom9_205 ++
    atom9_206 ++
    atom9_207 ++
    atom9_208 ++
    atom9_209 ++
    atom9_210 ++
    atom9_211 ++
    atom9_212 ++
    atom9_213 ++
    atom9_214 ++
    atom9_215 ++
    atom9_216 ++
    atom9_217 ++
    atom9_218 ++
    atom9_219 ++
    atom9_220 ++
    atom9_221 ++
    atom9_222 ++
    atom9_223 ++
    atom9_224 ++
    atom9_225 ++
    atom9_226 ++
    atom9_227 ++
    atom9_228 ++
    atom9_229 ++
    atom9_230 ++
    atom9_231 ++
    atom9_232 ++
    atom9_233 ++
    atom9_234 ++
    atom9_235 ++
    atom9_236 ++
    atom9_237 ++
    atom9_238 ++
    atom9_239 ++
    atom9_240 ++
    atom9_241 ++
    atom9_242 ++
    atom9_243 ++
    atom9_244 ++
    atom9_245 ++
    atom9_246 ++
    atom9_247 ++
    atom9_248 ++
    atom9_249 ++
    atom9_250 ++
    atom9_251 ++
    atom9_252 ++
    atom9_253 ++
    atom9_254 ++
    atom9_255 ++
    atom9_256 ++
    atom9_257 ++
    atom9_258 ++
    atom9_259 ++
    atom9_260 ++
    atom9_261 ++
    atom9_262 ++
    atom9_263 ++
    (atom9_264 ++ atom9_265) ++
    atom9_266 ++
    atom9_267 ++
    atom9_268 ++
    (atom9_269 ++ atom9_270) ++
    atom9_271 ++
    atom9_272 ++
    atom9_273 ++
    (atom9_274 ++ atom9_275) ++
    atom9_276 ++
    atom9_277 ++
    atom9_278 := by
  simp (maxSteps := 1000000) only [final9, blocks9, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append,
    part9_0_eq, part9_1_eq, part9_2_eq, part9_3_eq, part9_4_eq, part9_5_eq, part9_6_eq, part9_7_eq, part9_8_eq, part9_9_eq, part9_11_eq, part9_16_eq, part9_18_eq, part9_48_eq, part9_248_eq, ← List.append_assoc]

end Gruppen2048.PC.ThreeFourTwoOne
