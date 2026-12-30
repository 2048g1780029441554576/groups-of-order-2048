module

public import Gruppen2048.Pc3421Layer
public import Gruppen2048.Pc342BaseParents
public import Gruppen2048.ShortWideBlockList
public import Gruppen2048.ShortWideBlock0
public import Gruppen2048.ShortWideBlock1
public import Gruppen2048.ShortWideBlock2
public import Gruppen2048.ShortWideBlock3
public import Gruppen2048.ShortWideBlock4
public import Gruppen2048.ShortWideBlock5
public import Gruppen2048.ShortWideBlock6
public import Gruppen2048.ShortWideBlock7
public import Gruppen2048.ShortWideBlock8
public import Gruppen2048.ShortWideBlock9
public import Gruppen2048.ShortWideBlock10
public import Gruppen2048.ShortWideBlock11
public import Gruppen2048.ShortWideBlock12
public import Gruppen2048.ShortWideBlock13
public import Gruppen2048.ShortWideBlock14
public import Gruppen2048.ShortWideBlock15
public import Gruppen2048.ShortWideBlock16

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ThreeFourTwoOne

open Mark TwoTwoThree

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

open ThreeFourTwo Mark.Slope
open ThreeThreeTwoOne (edgeList tablePass tablePass_append)

theorem sized : TwoSteps [3,4,2] final9 568648 := by
  rw [final_eq]
  have h := run0
    |>.append run1
    |>.append run2
    |>.append run3
    |>.append run4
    |>.append run5
    |>.append run6
    |>.append run7
    |>.append run8
    |>.append run9
    |>.append run10
    |>.append run11
    |>.append run12
    |>.append run13
    |>.append run14
    |>.append run15
    |>.append run16
    |>.append run17
    |>.append run18
    |>.append run19
    |>.append run20
    |>.append run21
    |>.append run22
    |>.append run23
    |>.append run24
    |>.append run25
    |>.append run26
    |>.append run27
    |>.append run28
    |>.append run29
    |>.append run30
    |>.append run31
    |>.append run32
    |>.append run33
    |>.append run34
    |>.append run35
    |>.append run36
    |>.append run37
    |>.append run38
    |>.append run39
    |>.append run40
    |>.append run41
    |>.append run42
    |>.append run43
    |>.append run44
    |>.append run45
    |>.append run46
    |>.append run47
    |>.append run48
    |>.append run49
    |>.append run50
    |>.append run51
    |>.append run52
    |>.append run53
    |>.append run54
    |>.append run55
    |>.append run56
    |>.append run57
    |>.append run58
    |>.append run59
    |>.append run60
    |>.append run61
    |>.append run62
    |>.append run63
    |>.append run64
    |>.append run65
    |>.append run66
    |>.append run67
    |>.append run68
    |>.append run69
    |>.append run70
    |>.append run71
    |>.append run72
    |>.append run73
    |>.append run74
    |>.append run75
    |>.append run76
    |>.append run77
    |>.append run78
    |>.append run79
    |>.append run80
    |>.append run81
    |>.append run82
    |>.append run83
    |>.append run84
    |>.append run85
    |>.append run86
    |>.append run87
    |>.append run88
    |>.append run89
    |>.append run90
    |>.append run91
    |>.append run92
    |>.append run93
    |>.append run94
    |>.append run95
    |>.append run96
    |>.append run97
    |>.append run98
    |>.append run99
    |>.append run100
    |>.append run101
    |>.append run102
    |>.append run103
    |>.append run104
    |>.append run105
    |>.append run106
    |>.append run107
    |>.append run108
    |>.append run109
    |>.append run110
    |>.append run111
    |>.append run112
    |>.append run113
    |>.append run114
    |>.append run115
    |>.append run116
    |>.append run117
    |>.append run118
    |>.append run119
    |>.append run120
    |>.append run121
    |>.append run122
    |>.append run123
    |>.append run124
    |>.append run125
    |>.append run126
    |>.append run127
    |>.append run128
    |>.append run129
    |>.append run130
    |>.append run131
    |>.append run132
    |>.append run133
    |>.append run134
    |>.append run135
    |>.append run136
    |>.append run137
    |>.append run138
    |>.append run139
    |>.append run140
    |>.append run141
    |>.append run142
    |>.append run143
    |>.append run144
    |>.append run145
    |>.append run146
    |>.append run147
    |>.append run148
    |>.append run149
    |>.append run150
    |>.append run151
    |>.append run152
    |>.append run153
    |>.append run154
    |>.append run155
    |>.append run156
    |>.append run157
    |>.append run158
    |>.append run159
    |>.append run160
    |>.append run161
    |>.append run162
    |>.append run163
    |>.append run164
    |>.append run165
    |>.append run166
    |>.append run167
    |>.append run168
    |>.append run169
    |>.append run170
    |>.append run171
    |>.append run172
    |>.append run173
    |>.append run174
    |>.append run175
    |>.append run176
    |>.append run177
    |>.append run178
    |>.append run179
    |>.append run180
    |>.append run181
    |>.append run182
    |>.append run183
    |>.append run184
    |>.append run185
    |>.append run186
    |>.append run187
    |>.append run188
    |>.append run189
    |>.append run190
    |>.append run191
    |>.append run192
    |>.append run193
    |>.append run194
    |>.append run195
    |>.append run196
    |>.append run197
    |>.append run198
    |>.append run199
    |>.append run200
    |>.append run201
    |>.append run202
    |>.append run203
    |>.append run204
    |>.append run205
    |>.append run206
    |>.append run207
    |>.append run208
    |>.append run209
    |>.append run210
    |>.append run211
    |>.append run212
    |>.append run213
    |>.append run214
    |>.append run215
    |>.append run216
    |>.append run217
    |>.append run218
    |>.append run219
    |>.append run220
    |>.append run221
    |>.append run222
    |>.append run223
    |>.append run224
    |>.append run225
    |>.append run226
    |>.append run227
    |>.append run228
    |>.append run229
    |>.append run230
    |>.append run231
    |>.append run232
    |>.append run233
    |>.append run234
    |>.append run235
    |>.append run236
    |>.append run237
    |>.append run238
    |>.append run239
    |>.append run240
    |>.append run241
    |>.append run242
    |>.append run243
    |>.append run244
    |>.append run245
    |>.append run246
    |>.append run247
    |>.append run248
    |>.append run249
    |>.append run250
    |>.append run251
    |>.append run252
    |>.append run253
    |>.append run254
    |>.append run255
    |>.append run256
    |>.append run257
    |>.append run258
    |>.append run259
    |>.append run260
    |>.append run261
    |>.append run262
    |>.append run263
    |>.append run264
  exact h

theorem exact_34211 : profileCount [3,4,2,1,1] = 568648 :=
  sized.total ThreeFourTwo.stage9 ThreeFourTwo.apart9 (by decide) (by decide)

end Gruppen2048.PC.ThreeFourTwoOne

