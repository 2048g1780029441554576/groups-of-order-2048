module
public import Gruppen2048.FlatLCheck0
public import Gruppen2048.FlatLCheck1
public import Gruppen2048.FlatLCheck2
public import Gruppen2048.FlatLCheck3
public import Gruppen2048.FlatLCheck4
public import Gruppen2048.FlatLCheck5
public import Gruppen2048.FlatLCheck6
public import Gruppen2048.FlatLCheck7
public import Gruppen2048.FlatLCheck8
public import Gruppen2048.FlatLCheck9
public import Gruppen2048.FlatLCheck10
public import Gruppen2048.FlatLCheck11
public import Gruppen2048.FlatLCheck12
public import Gruppen2048.FlatLCheck13
public import Gruppen2048.FlatLCheck14
public import Gruppen2048.FlatLCheck15

@[expose] public section
namespace Gruppen2048.Flat.L

set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem validRaw (i : I) : TestRaw i := by
  fin_cases i
  · exact validRaw0
  · exact validRaw1
  · exact validRaw2
  · exact validRaw3
  · exact validRaw4
  · exact validRaw5
  · exact validRaw6
  · exact validRaw7
  · exact validRaw8
  · exact validRaw9
  · exact validRaw10
  · exact validRaw11
  · exact validRaw12
  · exact validRaw13
  · exact validRaw14
  · exact validRaw15
theorem validNorm (i : I) : TestNorm i := by
  fin_cases i
  · exact validNorm0
  · exact validNorm1
  · exact validNorm2
  · exact validNorm3
  · exact validNorm4
  · exact validNorm5
  · exact validNorm6
  · exact validNorm7
  · exact validNorm8
  · exact validNorm9
  · exact validNorm10
  · exact validNorm11
  · exact validNorm12
  · exact validNorm13
  · exact validNorm14
  · exact validNorm15
theorem validLook (i : I) : TestLook i := by
  fin_cases i
  · exact validLook0
  · exact validLook1
  · exact validLook2
  · exact validLook3
  · exact validLook4
  · exact validLook5
  · exact validLook6
  · exact validLook7
  · exact validLook8
  · exact validLook9
  · exact validLook10
  · exact validLook11
  · exact validLook12
  · exact validLook13
  · exact validLook14
  · exact validLook15
theorem validGood (i : I) : TestGood i := by
  fin_cases i
  · exact validGood0
  · exact validGood1
  · exact validGood2
  · exact validGood3
  · exact validGood4
  · exact validGood5
  · exact validGood6
  · exact validGood7
  · exact validGood8
  · exact validGood9
  · exact validGood10
  · exact validGood11
  · exact validGood12
  · exact validGood13
  · exact validGood14
  · exact validGood15
theorem validRight (i : I) : TestRight i := by
  fin_cases i
  · exact validRight0
  · exact validRight1
  · exact validRight2
  · exact validRight3
  · exact validRight4
  · exact validRight5
  · exact validRight6
  · exact validRight7
  · exact validRight8
  · exact validRight9
  · exact validRight10
  · exact validRight11
  · exact validRight12
  · exact validRight13
  · exact validRight14
  · exact validRight15
theorem validCross (i : I) : TestCross i := by
  fin_cases i
  · exact validCross0
  · exact validCross1
  · exact validCross2
  · exact validCross3
  · exact validCross4
  · exact validCross5
  · exact validCross6
  · exact validCross7
  · exact validCross8
  · exact validCross9
  · exact validCross10
  · exact validCross11
  · exact validCross12
  · exact validCross13
  · exact validCross14
  · exact validCross15
theorem validLevels (i : I) : TestLevels i := by
  fin_cases i
  · exact validLevels0
  · exact validLevels1
  · exact validLevels2
  · exact validLevels3
  · exact validLevels4
  · exact validLevels5
  · exact validLevels6
  · exact validLevels7
  · exact validLevels8
  · exact validLevels9
  · exact validLevels10
  · exact validLevels11
  · exact validLevels12
  · exact validLevels13
  · exact validLevels14
  · exact validLevels15
theorem validCenter (i : I) : TestCenter i := by
  fin_cases i
  · exact validCenter0
  · exact validCenter1
  · exact validCenter2
  · exact validCenter3
  · exact validCenter4
  · exact validCenter5
  · exact validCenter6
  · exact validCenter7
  · exact validCenter8
  · exact validCenter9
  · exact validCenter10
  · exact validCenter11
  · exact validCenter12
  · exact validCenter13
  · exact validCenter14
  · exact validCenter15

end Gruppen2048.Flat.L
