module

public import Gruppen2048.ShortDeepParents
public import Gruppen2048.ShortDeepSum0
public import Gruppen2048.ShortDeepSum105
public import Gruppen2048.ShortDeepSum112
public import Gruppen2048.ShortDeepSum119
public import Gruppen2048.ShortDeepSum126
public import Gruppen2048.ShortDeepSum133
public import Gruppen2048.ShortDeepSum14
public import Gruppen2048.ShortDeepSum140
public import Gruppen2048.ShortDeepSum147
public import Gruppen2048.ShortDeepSum154
public import Gruppen2048.ShortDeepSum161
public import Gruppen2048.ShortDeepSum168
public import Gruppen2048.ShortDeepSum175
public import Gruppen2048.ShortDeepSum182
public import Gruppen2048.ShortDeepSum189
public import Gruppen2048.ShortDeepSum196
public import Gruppen2048.ShortDeepSum203
public import Gruppen2048.ShortDeepSum21
public import Gruppen2048.ShortDeepSum210
public import Gruppen2048.ShortDeepSum217
public import Gruppen2048.ShortDeepSum224
public import Gruppen2048.ShortDeepSum231
public import Gruppen2048.ShortDeepSum238
public import Gruppen2048.ShortDeepSum245
public import Gruppen2048.ShortDeepSum252
public import Gruppen2048.ShortDeepSum259
public import Gruppen2048.ShortDeepSum266
public import Gruppen2048.ShortDeepSum273
public import Gruppen2048.ShortDeepSum28
public import Gruppen2048.ShortDeepSum35
public import Gruppen2048.ShortDeepSum42
public import Gruppen2048.ShortDeepSum49
public import Gruppen2048.ShortDeepSum56
public import Gruppen2048.ShortDeepSum63
public import Gruppen2048.ShortDeepSum7
public import Gruppen2048.ShortDeepSum70
public import Gruppen2048.ShortDeepSum77
public import Gruppen2048.ShortDeepSum84
public import Gruppen2048.ShortDeepSum91
public import Gruppen2048.ShortDeepSum98

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeThreeTwoOneOne.LastOne

open Mark TwoTwoThree

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

/- Links geklammert wie `final10`: So stimmen die Listen Glied für Glied überein
und kein Abschnitt muss ausgefaltet werden. -/
theorem sized : BlockSize [3,3,2,1,1] 1 final10 135301 := by
  have h := sectionTotal0
    |>.append sectionTotal1
    |>.append sectionTotal2
    |>.append sectionTotal3
    |>.append sectionTotal4
    |>.append sectionTotal5
    |>.append sectionTotal6
    |>.append sectionTotal7
    |>.append sectionTotal8
    |>.append sectionTotal9
    |>.append sectionTotal10
    |>.append sectionTotal11
    |>.append sectionTotal12
    |>.append sectionTotal13
    |>.append sectionTotal14
    |>.append sectionTotal15
    |>.append sectionTotal16
    |>.append sectionTotal17
    |>.append sectionTotal18
    |>.append sectionTotal19
    |>.append sectionTotal20
    |>.append sectionTotal21
    |>.append sectionTotal22
    |>.append sectionTotal23
    |>.append sectionTotal24
    |>.append sectionTotal25
    |>.append sectionTotal26
    |>.append sectionTotal27
    |>.append sectionTotal28
    |>.append sectionTotal29
    |>.append sectionTotal30
    |>.append sectionTotal31
    |>.append sectionTotal32
    |>.append sectionTotal33
    |>.append sectionTotal34
    |>.append sectionTotal35
    |>.append sectionTotal36
    |>.append sectionTotal37
    |>.append sectionTotal38
    |>.append sectionTotal39
    |>.append sectionTotal40
    |>.append sectionTotal41
    |>.append sectionTotal42
    |>.append sectionTotal43
    |>.append sectionTotal44
    |>.append sectionTotal45
    |>.append sectionTotal46
    |>.append sectionTotal47
    |>.append sectionTotal48
    |>.append sectionTotal49
    |>.append sectionTotal50
    |>.append sectionTotal51
    |>.append sectionTotal52
    |>.append sectionTotal53
    |>.append sectionTotal54
    |>.append sectionTotal55
    |>.append sectionTotal56
    |>.append sectionTotal57
    |>.append sectionTotal58
    |>.append sectionTotal59
    |>.append sectionTotal60
    |>.append sectionTotal61
    |>.append sectionTotal62
    |>.append sectionTotal63
    |>.append sectionTotal64
    |>.append sectionTotal65
    |>.append sectionTotal66
    |>.append sectionTotal67
    |>.append sectionTotal68
    |>.append sectionTotal69
    |>.append sectionTotal70
    |>.append sectionTotal71
    |>.append sectionTotal72
    |>.append sectionTotal73
    |>.append sectionTotal74
    |>.append sectionTotal75
    |>.append sectionTotal76
    |>.append sectionTotal77
    |>.append sectionTotal78
    |>.append sectionTotal79
    |>.append sectionTotal80
    |>.append sectionTotal81
    |>.append sectionTotal82
    |>.append sectionTotal83
    |>.append sectionTotal84
    |>.append sectionTotal85
    |>.append sectionTotal86
    |>.append sectionTotal87
    |>.append sectionTotal88
    |>.append sectionTotal89
    |>.append sectionTotal90
    |>.append sectionTotal91
    |>.append sectionTotal92
    |>.append sectionTotal93
    |>.append sectionTotal94
    |>.append sectionTotal95
    |>.append sectionTotal96
    |>.append sectionTotal97
    |>.append sectionTotal98
    |>.append sectionTotal99
    |>.append sectionTotal100
    |>.append sectionTotal101
    |>.append sectionTotal102
    |>.append sectionTotal103
    |>.append sectionTotal104
    |>.append sectionTotal105
    |>.append sectionTotal106
    |>.append sectionTotal107
    |>.append sectionTotal108
    |>.append sectionTotal109
    |>.append sectionTotal110
    |>.append sectionTotal111
    |>.append sectionTotal112
    |>.append sectionTotal113
    |>.append sectionTotal114
    |>.append sectionTotal115
    |>.append sectionTotal116
    |>.append sectionTotal117
    |>.append sectionTotal118
    |>.append sectionTotal119
    |>.append sectionTotal120
    |>.append sectionTotal121
    |>.append sectionTotal122
    |>.append sectionTotal123
    |>.append sectionTotal124
    |>.append sectionTotal125
    |>.append sectionTotal126
    |>.append sectionTotal127
    |>.append sectionTotal128
    |>.append sectionTotal129
    |>.append sectionTotal130
    |>.append sectionTotal131
    |>.append sectionTotal132
    |>.append sectionTotal133
    |>.append sectionTotal134
    |>.append sectionTotal135
    |>.append sectionTotal136
    |>.append sectionTotal137
    |>.append sectionTotal138
    |>.append sectionTotal139
    |>.append sectionTotal140
    |>.append sectionTotal141
    |>.append sectionTotal142
    |>.append sectionTotal143
    |>.append sectionTotal144
    |>.append sectionTotal145
    |>.append sectionTotal146
    |>.append sectionTotal147
    |>.append sectionTotal148
    |>.append sectionTotal149
    |>.append sectionTotal150
    |>.append sectionTotal151
    |>.append sectionTotal152
    |>.append sectionTotal153
    |>.append sectionTotal154
    |>.append sectionTotal155
    |>.append sectionTotal156
    |>.append sectionTotal157
    |>.append sectionTotal158
    |>.append sectionTotal159
    |>.append sectionTotal160
    |>.append sectionTotal161
    |>.append sectionTotal162
    |>.append sectionTotal163
    |>.append sectionTotal164
    |>.append sectionTotal165
    |>.append sectionTotal166
    |>.append sectionTotal167
    |>.append sectionTotal168
    |>.append sectionTotal169
    |>.append sectionTotal170
    |>.append sectionTotal171
    |>.append sectionTotal172
    |>.append sectionTotal173
    |>.append sectionTotal174
    |>.append sectionTotal175
    |>.append sectionTotal176
    |>.append sectionTotal177
    |>.append sectionTotal178
    |>.append sectionTotal179
    |>.append sectionTotal180
    |>.append sectionTotal181
    |>.append sectionTotal182
    |>.append sectionTotal183
    |>.append sectionTotal184
    |>.append sectionTotal185
    |>.append sectionTotal186
    |>.append sectionTotal187
    |>.append sectionTotal188
    |>.append sectionTotal189
    |>.append sectionTotal190
    |>.append sectionTotal191
    |>.append sectionTotal192
    |>.append sectionTotal193
    |>.append sectionTotal194
    |>.append sectionTotal195
    |>.append sectionTotal196
    |>.append sectionTotal197
    |>.append sectionTotal198
    |>.append sectionTotal199
    |>.append sectionTotal200
    |>.append sectionTotal201
    |>.append sectionTotal202
    |>.append sectionTotal203
    |>.append sectionTotal204
    |>.append sectionTotal205
    |>.append sectionTotal206
    |>.append sectionTotal207
    |>.append sectionTotal208
    |>.append sectionTotal209
    |>.append sectionTotal210
    |>.append sectionTotal211
    |>.append sectionTotal212
    |>.append sectionTotal213
    |>.append sectionTotal214
    |>.append sectionTotal215
    |>.append sectionTotal216
    |>.append sectionTotal217
    |>.append sectionTotal218
    |>.append sectionTotal219
    |>.append sectionTotal220
    |>.append sectionTotal221
    |>.append sectionTotal222
    |>.append sectionTotal223
    |>.append sectionTotal224
    |>.append sectionTotal225
    |>.append sectionTotal226
    |>.append sectionTotal227
    |>.append sectionTotal228
    |>.append sectionTotal229
    |>.append sectionTotal230
    |>.append sectionTotal231
    |>.append sectionTotal232
    |>.append sectionTotal233
    |>.append sectionTotal234
    |>.append sectionTotal235
    |>.append sectionTotal236
    |>.append sectionTotal237
    |>.append sectionTotal238
    |>.append sectionTotal239
    |>.append sectionTotal240
    |>.append sectionTotal241
    |>.append sectionTotal242
    |>.append sectionTotal243
    |>.append sectionTotal244
    |>.append sectionTotal245
    |>.append sectionTotal246
    |>.append sectionTotal247
    |>.append sectionTotal248
    |>.append sectionTotal249
    |>.append sectionTotal250
    |>.append sectionTotal251
    |>.append sectionTotal252
    |>.append sectionTotal253
    |>.append sectionTotal254
    |>.append sectionTotal255
    |>.append sectionTotal256
    |>.append sectionTotal257
    |>.append sectionTotal258
    |>.append sectionTotal259
    |>.append sectionTotal260
    |>.append sectionTotal261
    |>.append sectionTotal262
    |>.append sectionTotal263
    |>.append sectionTotal264
    |>.append sectionTotal265
    |>.append sectionTotal266
    |>.append sectionTotal267
    |>.append sectionTotal268
    |>.append sectionTotal269
    |>.append sectionTotal270
    |>.append sectionTotal271
    |>.append sectionTotal272
    |>.append sectionTotal273
    |>.append sectionTotal274
  exact h

theorem exact_332111 : profileCount [3,3,2,1,1,1] = 135301 :=
  sized.count_eq stage10 apart10 (by decide) (by decide)

end Gruppen2048.PC.ThreeThreeTwoOneOne.LastOne

