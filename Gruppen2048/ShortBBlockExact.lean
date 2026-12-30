module

public import Gruppen2048.Pc3421Layer
public import Gruppen2048.Pc333BaseParents
public import Gruppen2048.ShortBBlockList
public import Gruppen2048.ShortBBlock0
public import Gruppen2048.ShortBBlock1
public import Gruppen2048.ShortBBlock2
public import Gruppen2048.ShortBBlock3
public import Gruppen2048.ShortBBlock4
public import Gruppen2048.ShortBBlock5
public import Gruppen2048.ShortBBlock6
public import Gruppen2048.ShortBBlock7
public import Gruppen2048.ShortBBlock8
public import Gruppen2048.ShortBBlock9
public import Gruppen2048.ShortBBlock10

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.ShortB.Block

open Mark TwoTwoThree ThreeThreeThree ThreeFourTwoOne Mark.Slope

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

theorem sized : TwoSteps [3,3,3] ThreeThreeThree.final9 559738 := by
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
  exact h

theorem exact_33311 : profileCount [3,3,3,1,1] = 559738 :=
  sized.total ThreeThreeThree.stage9 ThreeThreeThree.apart9 (by decide) (by decide)

end Gruppen2048.PC.ShortB.Block
