module

public import Gruppen2048.FlatPrune
public import Gruppen2048.FlatSample
public import Gruppen2048.FlatCert9x1
public import Gruppen2048.FlatCert9x512
public import Gruppen2048.FlatCert9x513
public import Gruppen2048.FlatCert9x1024
public import Gruppen2048.FlatCert9x1028
public import Gruppen2048.FlatCert9x1032
public import Gruppen2048.FlatCert9x12032
public import Gruppen2048.FlatCert9x12036
public import Gruppen2048.FlatCert9x12048
public import Gruppen2048.Pc4211111BaseRows0
public import Gruppen2048.Pc4211111BaseRows1
public import Gruppen2048.Pc4211111BaseRows10
public import Gruppen2048.Pc4211111BaseRows100
public import Gruppen2048.Pc4211111BaseRows101
public import Gruppen2048.Pc4211111BaseRows102
public import Gruppen2048.Pc4211111BaseRows103
public import Gruppen2048.Pc4211111BaseRows104
public import Gruppen2048.Pc4211111BaseRows105
public import Gruppen2048.Pc4211111BaseRows106
public import Gruppen2048.Pc4211111BaseRows107
public import Gruppen2048.Pc4211111BaseRows108
public import Gruppen2048.Pc4211111BaseRows109
public import Gruppen2048.Pc4211111BaseRows11
public import Gruppen2048.Pc4211111BaseRows12
public import Gruppen2048.Pc4211111BaseRows13
public import Gruppen2048.Pc4211111BaseRows14
public import Gruppen2048.Pc4211111BaseRows15
public import Gruppen2048.Pc4211111BaseRows16
public import Gruppen2048.Pc4211111BaseRows17
public import Gruppen2048.Pc4211111BaseRows18
public import Gruppen2048.Pc4211111BaseRows19
public import Gruppen2048.Pc4211111BaseRows2
public import Gruppen2048.Pc4211111BaseRows20
public import Gruppen2048.Pc4211111BaseRows21
public import Gruppen2048.Pc4211111BaseRows22
public import Gruppen2048.Pc4211111BaseRows23
public import Gruppen2048.Pc4211111BaseRows24
public import Gruppen2048.Pc4211111BaseRows25
public import Gruppen2048.Pc4211111BaseRows26
public import Gruppen2048.Pc4211111BaseRows27
public import Gruppen2048.Pc4211111BaseRows28
public import Gruppen2048.Pc4211111BaseRows29
public import Gruppen2048.Pc4211111BaseRows3
public import Gruppen2048.Pc4211111BaseRows30
public import Gruppen2048.Pc4211111BaseRows31
public import Gruppen2048.Pc4211111BaseRows32
public import Gruppen2048.Pc4211111BaseRows33
public import Gruppen2048.Pc4211111BaseRows34
public import Gruppen2048.Pc4211111BaseRows35
public import Gruppen2048.Pc4211111BaseRows36
public import Gruppen2048.Pc4211111BaseRows37
public import Gruppen2048.Pc4211111BaseRows38
public import Gruppen2048.Pc4211111BaseRows39
public import Gruppen2048.Pc4211111BaseRows4
public import Gruppen2048.Pc4211111BaseRows40
public import Gruppen2048.Pc4211111BaseRows41
public import Gruppen2048.Pc4211111BaseRows42
public import Gruppen2048.Pc4211111BaseRows43
public import Gruppen2048.Pc4211111BaseRows44
public import Gruppen2048.Pc4211111BaseRows45
public import Gruppen2048.Pc4211111BaseRows46
public import Gruppen2048.Pc4211111BaseRows47
public import Gruppen2048.Pc4211111BaseRows48
public import Gruppen2048.Pc4211111BaseRows49
public import Gruppen2048.Pc4211111BaseRows5
public import Gruppen2048.Pc4211111BaseRows6
public import Gruppen2048.Pc4211111BaseRows7
public import Gruppen2048.Pc4211111BaseRows75
public import Gruppen2048.Pc4211111BaseRows76
public import Gruppen2048.Pc4211111BaseRows77
public import Gruppen2048.Pc4211111BaseRows78
public import Gruppen2048.Pc4211111BaseRows79
public import Gruppen2048.Pc4211111BaseRows8
public import Gruppen2048.Pc4211111BaseRows80
public import Gruppen2048.Pc4211111BaseRows81
public import Gruppen2048.Pc4211111BaseRows82
public import Gruppen2048.Pc4211111BaseRows83
public import Gruppen2048.Pc4211111BaseRows84
public import Gruppen2048.Pc4211111BaseRows85
public import Gruppen2048.Pc4211111BaseRows86
public import Gruppen2048.Pc4211111BaseRows87
public import Gruppen2048.Pc4211111BaseRows88
public import Gruppen2048.Pc4211111BaseRows89
public import Gruppen2048.Pc4211111BaseRows9
public import Gruppen2048.Pc4211111BaseRows90
public import Gruppen2048.Pc4211111BaseRows91
public import Gruppen2048.Pc4211111BaseRows92
public import Gruppen2048.Pc4211111BaseRows93
public import Gruppen2048.Pc4211111BaseRows94
public import Gruppen2048.Pc4211111BaseRows95
public import Gruppen2048.Pc4211111BaseRows96
public import Gruppen2048.Pc4211111BaseRows97
public import Gruppen2048.Pc4211111BaseRows98
public import Gruppen2048.Pc4211111BaseRows99

@[expose] public section

namespace Gruppen2048.Flat

open PC PC.Mark PC.FourTwo
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem pos9 : 0 < [4,2,1,1,1].length := by decide +kernel

theorem fibres9_0 : BasisBlock [4,2,1,1,1] 1 r9_0 bases10_0 :=
  Index.block mark9_0 ready9_0 pos9 viable9_0 moves9_0
    (fun _ ha => sub9_0 ha) good9_0 pass9_0

theorem pick9_0 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_0 bases10_0 [r10_0] :=
  .keep row10_0 (
  .drop row10_4 (discard mark9_0 ready9_0 pos9 row10_4 viable10_4) (
  .drop row10_8 (discard mark9_0 ready9_0 pos9 row10_8 viable10_8) (
  .drop row10_32 (discard mark9_0 ready9_0 pos9 row10_32 viable10_32) (
  .drop row10_40 (discard mark9_0 ready9_0 pos9 row10_40 viable10_40) (
  .drop row10_44 (discard mark9_0 ready9_0 pos9 row10_44 viable10_44) (
  .drop row10_48 (discard mark9_0 ready9_0 pos9 row10_48 viable10_48) (
  .drop row10_64 (discard mark9_0 ready9_0 pos9 row10_64 viable10_64) (
  .drop row10_68 (discard mark9_0 ready9_0 pos9 row10_68 viable10_68) (
  .drop row10_224 (discard mark9_0 ready9_0 pos9 row10_224 viable10_224) (
  .drop row10_228 (discard mark9_0 ready9_0 pos9 row10_228 viable10_228) (
  .drop row10_256 (discard mark9_0 ready9_0 pos9 row10_256 viable10_256) (
  .drop row10_260 (discard mark9_0 ready9_0 pos9 row10_260 viable10_260) (
  .drop row10_264 (discard mark9_0 ready9_0 pos9 row10_264 viable10_264) (
  .drop row10_288 (discard mark9_0 ready9_0 pos9 row10_288 viable10_288) (
  .drop row10_296 (discard mark9_0 ready9_0 pos9 row10_296 viable10_296) (
  .drop row10_300 (discard mark9_0 ready9_0 pos9 row10_300 viable10_300) (
  .drop row10_304 (discard mark9_0 ready9_0 pos9 row10_304 viable10_304) (
  .drop row10_320 (discard mark9_0 ready9_0 pos9 row10_320 viable10_320) (
  .drop row10_324 (discard mark9_0 ready9_0 pos9 row10_324 viable10_324) (
  .drop row10_480 (discard mark9_0 ready9_0 pos9 row10_480 viable10_480) (
  .drop row10_484 (discard mark9_0 ready9_0 pos9 row10_484 viable10_484) (
  .drop row10_512 (discard mark9_0 ready9_0 pos9 row10_512 viable10_512) (
  .drop row10_516 (discard mark9_0 ready9_0 pos9 row10_516 viable10_516) (
  .drop row10_520 (discard mark9_0 ready9_0 pos9 row10_520 viable10_520) (
  .drop row10_544 (discard mark9_0 ready9_0 pos9 row10_544 viable10_544) (
  .drop row10_552 (discard mark9_0 ready9_0 pos9 row10_552 viable10_552) (
  .drop row10_556 (discard mark9_0 ready9_0 pos9 row10_556 viable10_556) (
  .drop row10_560 (discard mark9_0 ready9_0 pos9 row10_560 viable10_560) (
  .drop row10_576 (discard mark9_0 ready9_0 pos9 row10_576 viable10_576) (
  .drop row10_580 (discard mark9_0 ready9_0 pos9 row10_580 viable10_580) (
  .drop row10_736 (discard mark9_0 ready9_0 pos9 row10_736 viable10_736) (
  .drop row10_740 (discard mark9_0 ready9_0 pos9 row10_740 viable10_740) (
  .drop row10_768 (discard mark9_0 ready9_0 pos9 row10_768 viable10_768) (
  .drop row10_772 (discard mark9_0 ready9_0 pos9 row10_772 viable10_772) (
  .drop row10_776 (discard mark9_0 ready9_0 pos9 row10_776 viable10_776) (
  .drop row10_800 (discard mark9_0 ready9_0 pos9 row10_800 viable10_800) (
  .drop row10_808 (discard mark9_0 ready9_0 pos9 row10_808 viable10_808) (
  .drop row10_812 (discard mark9_0 ready9_0 pos9 row10_812 viable10_812) (
  .drop row10_816 (discard mark9_0 ready9_0 pos9 row10_816 viable10_816) (
  .drop row10_832 (discard mark9_0 ready9_0 pos9 row10_832 viable10_832) (
  .drop row10_836 (discard mark9_0 ready9_0 pos9 row10_836 viable10_836) (
  .drop row10_992 (discard mark9_0 ready9_0 pos9 row10_992 viable10_992) (
  .drop row10_996 (discard mark9_0 ready9_0 pos9 row10_996 viable10_996) (
  .nil))))))))))))))))))))))))))))))))))))))))))))

theorem step9_0 : Step [4,2,1,1,1] r9_0 [r10_0] :=
  step mark9_0 ready9_0 pos9 fibres9_0 pick9_0

theorem fibres9_1 : BasisBlock [4,2,1,1,1] 1 r9_1 bases10_1 :=
  Index.block mark9_1 ready9_1 pos9 viable9_1 moves9_1
    (fun _ ha => sub9_1 ha) good9_1 pass9_1

theorem pick9_1 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_1 bases10_1 [] :=
  .drop row10_1024 (discard mark9_1 ready9_1 pos9 row10_1024 viable10_1024) (
  .drop row10_1028 (discard mark9_1 ready9_1 pos9 row10_1028 viable10_1028) (
  .drop row10_1032 (discard mark9_1 ready9_1 pos9 row10_1032 viable10_1032) (
  .drop row10_1040 (discard mark9_1 ready9_1 pos9 row10_1040 viable10_1040) (
  .drop row10_1056 (discard mark9_1 ready9_1 pos9 row10_1056 viable10_1056) (
  .drop row10_1064 (discard mark9_1 ready9_1 pos9 row10_1064 viable10_1064) (
  .drop row10_1068 (discard mark9_1 ready9_1 pos9 row10_1068 viable10_1068) (
  .drop row10_1072 (discard mark9_1 ready9_1 pos9 row10_1072 viable10_1072) (
  .drop row10_1088 (discard mark9_1 ready9_1 pos9 row10_1088 viable10_1088) (
  .drop row10_1092 (discard mark9_1 ready9_1 pos9 row10_1092 viable10_1092) (
  .drop row10_1152 (discard mark9_1 ready9_1 pos9 row10_1152 viable10_1152) (
  .drop row10_1160 (discard mark9_1 ready9_1 pos9 row10_1160 viable10_1160) (
  .drop row10_1168 (discard mark9_1 ready9_1 pos9 row10_1168 viable10_1168) (
  .drop row10_1172 (discard mark9_1 ready9_1 pos9 row10_1172 viable10_1172) (
  .drop row10_1176 (discard mark9_1 ready9_1 pos9 row10_1176 viable10_1176) (
  .drop row10_1216 (discard mark9_1 ready9_1 pos9 row10_1216 viable10_1216) (
  .drop row10_1220 (discard mark9_1 ready9_1 pos9 row10_1220 viable10_1220) (
  .drop row10_1248 (discard mark9_1 ready9_1 pos9 row10_1248 viable10_1248) (
  .drop row10_1252 (discard mark9_1 ready9_1 pos9 row10_1252 viable10_1252) (
  .drop row10_1280 (discard mark9_1 ready9_1 pos9 row10_1280 viable10_1280) (
  .drop row10_1284 (discard mark9_1 ready9_1 pos9 row10_1284 viable10_1284) (
  .drop row10_1288 (discard mark9_1 ready9_1 pos9 row10_1288 viable10_1288) (
  .drop row10_1296 (discard mark9_1 ready9_1 pos9 row10_1296 viable10_1296) (
  .drop row10_1312 (discard mark9_1 ready9_1 pos9 row10_1312 viable10_1312) (
  .drop row10_1320 (discard mark9_1 ready9_1 pos9 row10_1320 viable10_1320) (
  .drop row10_1324 (discard mark9_1 ready9_1 pos9 row10_1324 viable10_1324) (
  .drop row10_1328 (discard mark9_1 ready9_1 pos9 row10_1328 viable10_1328) (
  .drop row10_1344 (discard mark9_1 ready9_1 pos9 row10_1344 viable10_1344) (
  .drop row10_1348 (discard mark9_1 ready9_1 pos9 row10_1348 viable10_1348) (
  .drop row10_1408 (discard mark9_1 ready9_1 pos9 row10_1408 viable10_1408) (
  .drop row10_1416 (discard mark9_1 ready9_1 pos9 row10_1416 viable10_1416) (
  .drop row10_1424 (discard mark9_1 ready9_1 pos9 row10_1424 viable10_1424) (
  .drop row10_1428 (discard mark9_1 ready9_1 pos9 row10_1428 viable10_1428) (
  .drop row10_1432 (discard mark9_1 ready9_1 pos9 row10_1432 viable10_1432) (
  .drop row10_1472 (discard mark9_1 ready9_1 pos9 row10_1472 viable10_1472) (
  .drop row10_1476 (discard mark9_1 ready9_1 pos9 row10_1476 viable10_1476) (
  .drop row10_1504 (discard mark9_1 ready9_1 pos9 row10_1504 viable10_1504) (
  .drop row10_1508 (discard mark9_1 ready9_1 pos9 row10_1508 viable10_1508) (
  .drop row10_1536 (discard mark9_1 ready9_1 pos9 row10_1536 viable10_1536) (
  .drop row10_1540 (discard mark9_1 ready9_1 pos9 row10_1540 viable10_1540) (
  .drop row10_1544 (discard mark9_1 ready9_1 pos9 row10_1544 viable10_1544) (
  .drop row10_1552 (discard mark9_1 ready9_1 pos9 row10_1552 viable10_1552) (
  .drop row10_1568 (discard mark9_1 ready9_1 pos9 row10_1568 viable10_1568) (
  .drop row10_1576 (discard mark9_1 ready9_1 pos9 row10_1576 viable10_1576) (
  .drop row10_1580 (discard mark9_1 ready9_1 pos9 row10_1580 viable10_1580) (
  .drop row10_1584 (discard mark9_1 ready9_1 pos9 row10_1584 viable10_1584) (
  .drop row10_1600 (discard mark9_1 ready9_1 pos9 row10_1600 viable10_1600) (
  .drop row10_1604 (discard mark9_1 ready9_1 pos9 row10_1604 viable10_1604) (
  .drop row10_1664 (discard mark9_1 ready9_1 pos9 row10_1664 viable10_1664) (
  .drop row10_1672 (discard mark9_1 ready9_1 pos9 row10_1672 viable10_1672) (
  .drop row10_1680 (discard mark9_1 ready9_1 pos9 row10_1680 viable10_1680) (
  .drop row10_1684 (discard mark9_1 ready9_1 pos9 row10_1684 viable10_1684) (
  .drop row10_1688 (discard mark9_1 ready9_1 pos9 row10_1688 viable10_1688) (
  .drop row10_1728 (discard mark9_1 ready9_1 pos9 row10_1728 viable10_1728) (
  .drop row10_1732 (discard mark9_1 ready9_1 pos9 row10_1732 viable10_1732) (
  .drop row10_1760 (discard mark9_1 ready9_1 pos9 row10_1760 viable10_1760) (
  .drop row10_1764 (discard mark9_1 ready9_1 pos9 row10_1764 viable10_1764) (
  .drop row10_1792 (discard mark9_1 ready9_1 pos9 row10_1792 viable10_1792) (
  .drop row10_1796 (discard mark9_1 ready9_1 pos9 row10_1796 viable10_1796) (
  .drop row10_1800 (discard mark9_1 ready9_1 pos9 row10_1800 viable10_1800) (
  .drop row10_1808 (discard mark9_1 ready9_1 pos9 row10_1808 viable10_1808) (
  .drop row10_1824 (discard mark9_1 ready9_1 pos9 row10_1824 viable10_1824) (
  .drop row10_1832 (discard mark9_1 ready9_1 pos9 row10_1832 viable10_1832) (
  .drop row10_1836 (discard mark9_1 ready9_1 pos9 row10_1836 viable10_1836) (
  .drop row10_1840 (discard mark9_1 ready9_1 pos9 row10_1840 viable10_1840) (
  .drop row10_1856 (discard mark9_1 ready9_1 pos9 row10_1856 viable10_1856) (
  .drop row10_1860 (discard mark9_1 ready9_1 pos9 row10_1860 viable10_1860) (
  .drop row10_1920 (discard mark9_1 ready9_1 pos9 row10_1920 viable10_1920) (
  .drop row10_1928 (discard mark9_1 ready9_1 pos9 row10_1928 viable10_1928) (
  .drop row10_1936 (discard mark9_1 ready9_1 pos9 row10_1936 viable10_1936) (
  .drop row10_1940 (discard mark9_1 ready9_1 pos9 row10_1940 viable10_1940) (
  .drop row10_1944 (discard mark9_1 ready9_1 pos9 row10_1944 viable10_1944) (
  .drop row10_1984 (discard mark9_1 ready9_1 pos9 row10_1984 viable10_1984) (
  .drop row10_1988 (discard mark9_1 ready9_1 pos9 row10_1988 viable10_1988) (
  .drop row10_2016 (discard mark9_1 ready9_1 pos9 row10_2016 viable10_2016) (
  .drop row10_2020 (discard mark9_1 ready9_1 pos9 row10_2020 viable10_2020) (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem step9_1 : Step [4,2,1,1,1] r9_1 [] :=
  step mark9_1 ready9_1 pos9 fibres9_1 pick9_1

theorem fibres9_512 : BasisBlock [4,2,1,1,1] 1 r9_512 bases10_512 :=
  Index.block mark9_512 ready9_512 pos9 viable9_512 moves9_512
    (fun _ ha => sub9_512 ha) good9_512 pass9_512

theorem pick9_512 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_512 bases10_512 [] :=
  .drop row10_2048 (discard mark9_512 ready9_512 pos9 row10_2048 viable10_2048) (
  .drop row10_2052 (discard mark9_512 ready9_512 pos9 row10_2052 viable10_2052) (
  .drop row10_2056 (discard mark9_512 ready9_512 pos9 row10_2056 viable10_2056) (
  .drop row10_2080 (discard mark9_512 ready9_512 pos9 row10_2080 viable10_2080) (
  .drop row10_2088 (discard mark9_512 ready9_512 pos9 row10_2088 viable10_2088) (
  .drop row10_2092 (discard mark9_512 ready9_512 pos9 row10_2092 viable10_2092) (
  .drop row10_2096 (discard mark9_512 ready9_512 pos9 row10_2096 viable10_2096) (
  .drop row10_2112 (discard mark9_512 ready9_512 pos9 row10_2112 viable10_2112) (
  .drop row10_2116 (discard mark9_512 ready9_512 pos9 row10_2116 viable10_2116) (
  .drop row10_2272 (discard mark9_512 ready9_512 pos9 row10_2272 viable10_2272) (
  .drop row10_2276 (discard mark9_512 ready9_512 pos9 row10_2276 viable10_2276) (
  .drop row10_2304 (discard mark9_512 ready9_512 pos9 row10_2304 viable10_2304) (
  .drop row10_2308 (discard mark9_512 ready9_512 pos9 row10_2308 viable10_2308) (
  .drop row10_2312 (discard mark9_512 ready9_512 pos9 row10_2312 viable10_2312) (
  .drop row10_2336 (discard mark9_512 ready9_512 pos9 row10_2336 viable10_2336) (
  .drop row10_2344 (discard mark9_512 ready9_512 pos9 row10_2344 viable10_2344) (
  .drop row10_2348 (discard mark9_512 ready9_512 pos9 row10_2348 viable10_2348) (
  .drop row10_2352 (discard mark9_512 ready9_512 pos9 row10_2352 viable10_2352) (
  .drop row10_2368 (discard mark9_512 ready9_512 pos9 row10_2368 viable10_2368) (
  .drop row10_2372 (discard mark9_512 ready9_512 pos9 row10_2372 viable10_2372) (
  .drop row10_2528 (discard mark9_512 ready9_512 pos9 row10_2528 viable10_2528) (
  .drop row10_2532 (discard mark9_512 ready9_512 pos9 row10_2532 viable10_2532) (
  .nil))))))))))))))))))))))

theorem step9_512 : Step [4,2,1,1,1] r9_512 [] :=
  step mark9_512 ready9_512 pos9 fibres9_512 pick9_512

theorem fibres9_513 : BasisBlock [4,2,1,1,1] 1 r9_513 bases10_513 :=
  Index.block mark9_513 ready9_513 pos9 viable9_513 moves9_513
    (fun _ ha => sub9_513 ha) good9_513 pass9_513

theorem pick9_513 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_513 bases10_513 [] :=
  .drop row10_3072 (discard mark9_513 ready9_513 pos9 row10_3072 viable10_3072) (
  .drop row10_3076 (discard mark9_513 ready9_513 pos9 row10_3076 viable10_3076) (
  .drop row10_3080 (discard mark9_513 ready9_513 pos9 row10_3080 viable10_3080) (
  .drop row10_3088 (discard mark9_513 ready9_513 pos9 row10_3088 viable10_3088) (
  .drop row10_3104 (discard mark9_513 ready9_513 pos9 row10_3104 viable10_3104) (
  .drop row10_3112 (discard mark9_513 ready9_513 pos9 row10_3112 viable10_3112) (
  .drop row10_3116 (discard mark9_513 ready9_513 pos9 row10_3116 viable10_3116) (
  .drop row10_3120 (discard mark9_513 ready9_513 pos9 row10_3120 viable10_3120) (
  .drop row10_3136 (discard mark9_513 ready9_513 pos9 row10_3136 viable10_3136) (
  .drop row10_3140 (discard mark9_513 ready9_513 pos9 row10_3140 viable10_3140) (
  .drop row10_3200 (discard mark9_513 ready9_513 pos9 row10_3200 viable10_3200) (
  .drop row10_3208 (discard mark9_513 ready9_513 pos9 row10_3208 viable10_3208) (
  .drop row10_3216 (discard mark9_513 ready9_513 pos9 row10_3216 viable10_3216) (
  .drop row10_3220 (discard mark9_513 ready9_513 pos9 row10_3220 viable10_3220) (
  .drop row10_3224 (discard mark9_513 ready9_513 pos9 row10_3224 viable10_3224) (
  .drop row10_3264 (discard mark9_513 ready9_513 pos9 row10_3264 viable10_3264) (
  .drop row10_3268 (discard mark9_513 ready9_513 pos9 row10_3268 viable10_3268) (
  .drop row10_3296 (discard mark9_513 ready9_513 pos9 row10_3296 viable10_3296) (
  .drop row10_3300 (discard mark9_513 ready9_513 pos9 row10_3300 viable10_3300) (
  .drop row10_3328 (discard mark9_513 ready9_513 pos9 row10_3328 viable10_3328) (
  .drop row10_3332 (discard mark9_513 ready9_513 pos9 row10_3332 viable10_3332) (
  .drop row10_3336 (discard mark9_513 ready9_513 pos9 row10_3336 viable10_3336) (
  .drop row10_3344 (discard mark9_513 ready9_513 pos9 row10_3344 viable10_3344) (
  .drop row10_3360 (discard mark9_513 ready9_513 pos9 row10_3360 viable10_3360) (
  .drop row10_3368 (discard mark9_513 ready9_513 pos9 row10_3368 viable10_3368) (
  .drop row10_3372 (discard mark9_513 ready9_513 pos9 row10_3372 viable10_3372) (
  .drop row10_3376 (discard mark9_513 ready9_513 pos9 row10_3376 viable10_3376) (
  .drop row10_3392 (discard mark9_513 ready9_513 pos9 row10_3392 viable10_3392) (
  .drop row10_3396 (discard mark9_513 ready9_513 pos9 row10_3396 viable10_3396) (
  .drop row10_3456 (discard mark9_513 ready9_513 pos9 row10_3456 viable10_3456) (
  .drop row10_3464 (discard mark9_513 ready9_513 pos9 row10_3464 viable10_3464) (
  .drop row10_3472 (discard mark9_513 ready9_513 pos9 row10_3472 viable10_3472) (
  .drop row10_3476 (discard mark9_513 ready9_513 pos9 row10_3476 viable10_3476) (
  .drop row10_3480 (discard mark9_513 ready9_513 pos9 row10_3480 viable10_3480) (
  .drop row10_3520 (discard mark9_513 ready9_513 pos9 row10_3520 viable10_3520) (
  .drop row10_3524 (discard mark9_513 ready9_513 pos9 row10_3524 viable10_3524) (
  .drop row10_3552 (discard mark9_513 ready9_513 pos9 row10_3552 viable10_3552) (
  .drop row10_3556 (discard mark9_513 ready9_513 pos9 row10_3556 viable10_3556) (
  .nil))))))))))))))))))))))))))))))))))))))

theorem step9_513 : Step [4,2,1,1,1] r9_513 [] :=
  step mark9_513 ready9_513 pos9 fibres9_513 pick9_513

theorem fibres9_1024 : BasisBlock [4,2,1,1,1] 1 r9_1024 bases10_1024 :=
  Index.block mark9_1024 ready9_1024 pos9 viable9_1024 moves9_1024
    (fun _ ha => sub9_1024 ha) good9_1024 pass9_1024

theorem pick9_1024 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_1024 bases10_1024 [r10_4608, r10_4612, r10_4616] :=
  .drop row10_4096 (discard mark9_1024 ready9_1024 pos9 row10_4096 viable10_4096) (
  .drop row10_4100 (discard mark9_1024 ready9_1024 pos9 row10_4100 viable10_4100) (
  .drop row10_4104 (discard mark9_1024 ready9_1024 pos9 row10_4104 viable10_4104) (
  .drop row10_4128 (discard mark9_1024 ready9_1024 pos9 row10_4128 viable10_4128) (
  .drop row10_4136 (discard mark9_1024 ready9_1024 pos9 row10_4136 viable10_4136) (
  .drop row10_4140 (discard mark9_1024 ready9_1024 pos9 row10_4140 viable10_4140) (
  .drop row10_4144 (discard mark9_1024 ready9_1024 pos9 row10_4144 viable10_4144) (
  .drop row10_4160 (discard mark9_1024 ready9_1024 pos9 row10_4160 viable10_4160) (
  .drop row10_4164 (discard mark9_1024 ready9_1024 pos9 row10_4164 viable10_4164) (
  .drop row10_4320 (discard mark9_1024 ready9_1024 pos9 row10_4320 viable10_4320) (
  .drop row10_4324 (discard mark9_1024 ready9_1024 pos9 row10_4324 viable10_4324) (
  .keep row10_4608 (
  .keep row10_4612 (
  .keep row10_4616 (
  .drop row10_4640 (discard mark9_1024 ready9_1024 pos9 row10_4640 viable10_4640) (
  .drop row10_4648 (discard mark9_1024 ready9_1024 pos9 row10_4648 viable10_4648) (
  .drop row10_4652 (discard mark9_1024 ready9_1024 pos9 row10_4652 viable10_4652) (
  .drop row10_4656 (discard mark9_1024 ready9_1024 pos9 row10_4656 viable10_4656) (
  .drop row10_4672 (discard mark9_1024 ready9_1024 pos9 row10_4672 viable10_4672) (
  .drop row10_4676 (discard mark9_1024 ready9_1024 pos9 row10_4676 viable10_4676) (
  .drop row10_4832 (discard mark9_1024 ready9_1024 pos9 row10_4832 viable10_4832) (
  .drop row10_4836 (discard mark9_1024 ready9_1024 pos9 row10_4836 viable10_4836) (
  .drop row10_4864 (discard mark9_1024 ready9_1024 pos9 row10_4864 viable10_4864) (
  .drop row10_4868 (discard mark9_1024 ready9_1024 pos9 row10_4868 viable10_4868) (
  .drop row10_4872 (discard mark9_1024 ready9_1024 pos9 row10_4872 viable10_4872) (
  .drop row10_4896 (discard mark9_1024 ready9_1024 pos9 row10_4896 viable10_4896) (
  .drop row10_4904 (discard mark9_1024 ready9_1024 pos9 row10_4904 viable10_4904) (
  .drop row10_4908 (discard mark9_1024 ready9_1024 pos9 row10_4908 viable10_4908) (
  .drop row10_4912 (discard mark9_1024 ready9_1024 pos9 row10_4912 viable10_4912) (
  .drop row10_4928 (discard mark9_1024 ready9_1024 pos9 row10_4928 viable10_4928) (
  .drop row10_4932 (discard mark9_1024 ready9_1024 pos9 row10_4932 viable10_4932) (
  .drop row10_5088 (discard mark9_1024 ready9_1024 pos9 row10_5088 viable10_5088) (
  .drop row10_5092 (discard mark9_1024 ready9_1024 pos9 row10_5092 viable10_5092) (
  .nil)))))))))))))))))))))))))))))))))

theorem step9_1024 : Step [4,2,1,1,1] r9_1024 [r10_4608, r10_4612, r10_4616] :=
  step mark9_1024 ready9_1024 pos9 fibres9_1024 pick9_1024

theorem fibres9_1028 : BasisBlock [4,2,1,1,1] 1 r9_1028 bases10_1028 :=
  Index.block mark9_1028 ready9_1028 pos9 viable9_1028 moves9_1028
    (fun _ ha => sub9_1028 ha) good9_1028 pass9_1028

theorem pick9_1028 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_1028 bases10_1028 [] :=
  .drop row10_5120 (discard mark9_1028 ready9_1028 pos9 row10_5120 viable10_5120) (
  .drop row10_5124 (discard mark9_1028 ready9_1028 pos9 row10_5124 viable10_5124) (
  .drop row10_5128 (discard mark9_1028 ready9_1028 pos9 row10_5128 viable10_5128) (
  .drop row10_5152 (discard mark9_1028 ready9_1028 pos9 row10_5152 viable10_5152) (
  .drop row10_5160 (discard mark9_1028 ready9_1028 pos9 row10_5160 viable10_5160) (
  .drop row10_5164 (discard mark9_1028 ready9_1028 pos9 row10_5164 viable10_5164) (
  .drop row10_5168 (discard mark9_1028 ready9_1028 pos9 row10_5168 viable10_5168) (
  .drop row10_5184 (discard mark9_1028 ready9_1028 pos9 row10_5184 viable10_5184) (
  .drop row10_5188 (discard mark9_1028 ready9_1028 pos9 row10_5188 viable10_5188) (
  .drop row10_5344 (discard mark9_1028 ready9_1028 pos9 row10_5344 viable10_5344) (
  .drop row10_5348 (discard mark9_1028 ready9_1028 pos9 row10_5348 viable10_5348) (
  .drop row10_5632 (discard mark9_1028 ready9_1028 pos9 row10_5632 viable10_5632) (
  .drop row10_5640 (discard mark9_1028 ready9_1028 pos9 row10_5640 viable10_5640) (
  .drop row10_5664 (discard mark9_1028 ready9_1028 pos9 row10_5664 viable10_5664) (
  .drop row10_5672 (discard mark9_1028 ready9_1028 pos9 row10_5672 viable10_5672) (
  .drop row10_5680 (discard mark9_1028 ready9_1028 pos9 row10_5680 viable10_5680) (
  .drop row10_5696 (discard mark9_1028 ready9_1028 pos9 row10_5696 viable10_5696) (
  .drop row10_5856 (discard mark9_1028 ready9_1028 pos9 row10_5856 viable10_5856) (
  .drop row10_5888 (discard mark9_1028 ready9_1028 pos9 row10_5888 viable10_5888) (
  .drop row10_5896 (discard mark9_1028 ready9_1028 pos9 row10_5896 viable10_5896) (
  .drop row10_5920 (discard mark9_1028 ready9_1028 pos9 row10_5920 viable10_5920) (
  .drop row10_5928 (discard mark9_1028 ready9_1028 pos9 row10_5928 viable10_5928) (
  .drop row10_5936 (discard mark9_1028 ready9_1028 pos9 row10_5936 viable10_5936) (
  .drop row10_5952 (discard mark9_1028 ready9_1028 pos9 row10_5952 viable10_5952) (
  .drop row10_6112 (discard mark9_1028 ready9_1028 pos9 row10_6112 viable10_6112) (
  .nil)))))))))))))))))))))))))

theorem step9_1028 : Step [4,2,1,1,1] r9_1028 [] :=
  step mark9_1028 ready9_1028 pos9 fibres9_1028 pick9_1028

theorem fibres9_1032 : BasisBlock [4,2,1,1,1] 1 r9_1032 bases10_1032 :=
  Index.block mark9_1032 ready9_1032 pos9 viable9_1032 moves9_1032
    (fun _ ha => sub9_1032 ha) good9_1032 pass9_1032

theorem pick9_1032 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_1032 bases10_1032 [] :=
  .drop row10_6144 (discard mark9_1032 ready9_1032 pos9 row10_6144 viable10_6144) (
  .drop row10_6148 (discard mark9_1032 ready9_1032 pos9 row10_6148 viable10_6148) (
  .drop row10_6152 (discard mark9_1032 ready9_1032 pos9 row10_6152 viable10_6152) (
  .drop row10_6156 (discard mark9_1032 ready9_1032 pos9 row10_6156 viable10_6156) (
  .drop row10_6160 (discard mark9_1032 ready9_1032 pos9 row10_6160 viable10_6160) (
  .drop row10_6176 (discard mark9_1032 ready9_1032 pos9 row10_6176 viable10_6176) (
  .drop row10_6180 (discard mark9_1032 ready9_1032 pos9 row10_6180 viable10_6180) (
  .drop row10_6184 (discard mark9_1032 ready9_1032 pos9 row10_6184 viable10_6184) (
  .drop row10_6188 (discard mark9_1032 ready9_1032 pos9 row10_6188 viable10_6188) (
  .drop row10_6192 (discard mark9_1032 ready9_1032 pos9 row10_6192 viable10_6192) (
  .drop row10_6208 (discard mark9_1032 ready9_1032 pos9 row10_6208 viable10_6208) (
  .drop row10_6212 (discard mark9_1032 ready9_1032 pos9 row10_6212 viable10_6212) (
  .drop row10_6224 (discard mark9_1032 ready9_1032 pos9 row10_6224 viable10_6224) (
  .drop row10_6228 (discard mark9_1032 ready9_1032 pos9 row10_6228 viable10_6228) (
  .drop row10_6272 (discard mark9_1032 ready9_1032 pos9 row10_6272 viable10_6272) (
  .drop row10_6280 (discard mark9_1032 ready9_1032 pos9 row10_6280 viable10_6280) (
  .drop row10_6288 (discard mark9_1032 ready9_1032 pos9 row10_6288 viable10_6288) (
  .drop row10_6292 (discard mark9_1032 ready9_1032 pos9 row10_6292 viable10_6292) (
  .drop row10_6296 (discard mark9_1032 ready9_1032 pos9 row10_6296 viable10_6296) (
  .drop row10_6300 (discard mark9_1032 ready9_1032 pos9 row10_6300 viable10_6300) (
  .drop row10_6336 (discard mark9_1032 ready9_1032 pos9 row10_6336 viable10_6336) (
  .drop row10_6340 (discard mark9_1032 ready9_1032 pos9 row10_6340 viable10_6340) (
  .drop row10_6352 (discard mark9_1032 ready9_1032 pos9 row10_6352 viable10_6352) (
  .drop row10_6356 (discard mark9_1032 ready9_1032 pos9 row10_6356 viable10_6356) (
  .drop row10_6368 (discard mark9_1032 ready9_1032 pos9 row10_6368 viable10_6368) (
  .drop row10_6372 (discard mark9_1032 ready9_1032 pos9 row10_6372 viable10_6372) (
  .drop row10_6384 (discard mark9_1032 ready9_1032 pos9 row10_6384 viable10_6384) (
  .drop row10_6388 (discard mark9_1032 ready9_1032 pos9 row10_6388 viable10_6388) (
  .drop row10_6656 (discard mark9_1032 ready9_1032 pos9 row10_6656 viable10_6656) (
  .drop row10_6660 (discard mark9_1032 ready9_1032 pos9 row10_6660 viable10_6660) (
  .drop row10_6664 (discard mark9_1032 ready9_1032 pos9 row10_6664 viable10_6664) (
  .drop row10_6668 (discard mark9_1032 ready9_1032 pos9 row10_6668 viable10_6668) (
  .drop row10_6672 (discard mark9_1032 ready9_1032 pos9 row10_6672 viable10_6672) (
  .drop row10_6720 (discard mark9_1032 ready9_1032 pos9 row10_6720 viable10_6720) (
  .drop row10_6724 (discard mark9_1032 ready9_1032 pos9 row10_6724 viable10_6724) (
  .drop row10_6736 (discard mark9_1032 ready9_1032 pos9 row10_6736 viable10_6736) (
  .drop row10_6784 (discard mark9_1032 ready9_1032 pos9 row10_6784 viable10_6784) (
  .drop row10_6792 (discard mark9_1032 ready9_1032 pos9 row10_6792 viable10_6792) (
  .drop row10_6800 (discard mark9_1032 ready9_1032 pos9 row10_6800 viable10_6800) (
  .drop row10_6804 (discard mark9_1032 ready9_1032 pos9 row10_6804 viable10_6804) (
  .drop row10_6848 (discard mark9_1032 ready9_1032 pos9 row10_6848 viable10_6848) (
  .drop row10_6852 (discard mark9_1032 ready9_1032 pos9 row10_6852 viable10_6852) (
  .drop row10_6864 (discard mark9_1032 ready9_1032 pos9 row10_6864 viable10_6864) (
  .drop row10_6868 (discard mark9_1032 ready9_1032 pos9 row10_6868 viable10_6868) (
  .drop row10_6912 (discard mark9_1032 ready9_1032 pos9 row10_6912 viable10_6912) (
  .drop row10_6916 (discard mark9_1032 ready9_1032 pos9 row10_6916 viable10_6916) (
  .drop row10_6920 (discard mark9_1032 ready9_1032 pos9 row10_6920 viable10_6920) (
  .drop row10_6924 (discard mark9_1032 ready9_1032 pos9 row10_6924 viable10_6924) (
  .drop row10_6928 (discard mark9_1032 ready9_1032 pos9 row10_6928 viable10_6928) (
  .drop row10_6976 (discard mark9_1032 ready9_1032 pos9 row10_6976 viable10_6976) (
  .drop row10_6980 (discard mark9_1032 ready9_1032 pos9 row10_6980 viable10_6980) (
  .drop row10_6992 (discard mark9_1032 ready9_1032 pos9 row10_6992 viable10_6992) (
  .drop row10_7040 (discard mark9_1032 ready9_1032 pos9 row10_7040 viable10_7040) (
  .drop row10_7048 (discard mark9_1032 ready9_1032 pos9 row10_7048 viable10_7048) (
  .drop row10_7056 (discard mark9_1032 ready9_1032 pos9 row10_7056 viable10_7056) (
  .drop row10_7060 (discard mark9_1032 ready9_1032 pos9 row10_7060 viable10_7060) (
  .drop row10_7104 (discard mark9_1032 ready9_1032 pos9 row10_7104 viable10_7104) (
  .drop row10_7108 (discard mark9_1032 ready9_1032 pos9 row10_7108 viable10_7108) (
  .drop row10_7120 (discard mark9_1032 ready9_1032 pos9 row10_7120 viable10_7120) (
  .drop row10_7124 (discard mark9_1032 ready9_1032 pos9 row10_7124 viable10_7124) (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem step9_1032 : Step [4,2,1,1,1] r9_1032 [] :=
  step mark9_1032 ready9_1032 pos9 fibres9_1032 pick9_1032

theorem fibres9_12032 : BasisBlock [4,2,1,1,1] 1 r9_12032 bases10_12032 :=
  Index.block mark9_12032 ready9_12032 pos9 viable9_12032 moves9_12032
    (fun _ ha => sub9_12032 ha) good9_12032 pass9_12032

theorem pick9_12032 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_12032 bases10_12032 [r10_15104] :=
  .keep row10_15104 (
  .drop row10_15108 (discard mark9_12032 ready9_12032 pos9 row10_15108 viable10_15108) (
  .drop row10_15112 (discard mark9_12032 ready9_12032 pos9 row10_15112 viable10_15112) (
  .drop row10_15116 (discard mark9_12032 ready9_12032 pos9 row10_15116 viable10_15116) (
  .drop row10_15120 (discard mark9_12032 ready9_12032 pos9 row10_15120 viable10_15120) (
  .drop row10_15140 (discard mark9_12032 ready9_12032 pos9 row10_15140 viable10_15140) (
  .drop row10_15148 (discard mark9_12032 ready9_12032 pos9 row10_15148 viable10_15148) (
  .drop row10_15152 (discard mark9_12032 ready9_12032 pos9 row10_15152 viable10_15152) (
  .drop row10_15184 (discard mark9_12032 ready9_12032 pos9 row10_15184 viable10_15184) (
  .drop row10_15188 (discard mark9_12032 ready9_12032 pos9 row10_15188 viable10_15188) (
  .drop row10_15232 (discard mark9_12032 ready9_12032 pos9 row10_15232 viable10_15232) (
  .drop row10_15240 (discard mark9_12032 ready9_12032 pos9 row10_15240 viable10_15240) (
  .drop row10_15248 (discard mark9_12032 ready9_12032 pos9 row10_15248 viable10_15248) (
  .drop row10_15252 (discard mark9_12032 ready9_12032 pos9 row10_15252 viable10_15252) (
  .drop row10_15256 (discard mark9_12032 ready9_12032 pos9 row10_15256 viable10_15256) (
  .drop row10_15260 (discard mark9_12032 ready9_12032 pos9 row10_15260 viable10_15260) (
  .drop row10_15312 (discard mark9_12032 ready9_12032 pos9 row10_15312 viable10_15312) (
  .drop row10_15316 (discard mark9_12032 ready9_12032 pos9 row10_15316 viable10_15316) (
  .drop row10_15348 (discard mark9_12032 ready9_12032 pos9 row10_15348 viable10_15348) (
  .drop row10_15360 (discard mark9_12032 ready9_12032 pos9 row10_15360 viable10_15360) (
  .drop row10_15364 (discard mark9_12032 ready9_12032 pos9 row10_15364 viable10_15364) (
  .drop row10_15368 (discard mark9_12032 ready9_12032 pos9 row10_15368 viable10_15368) (
  .drop row10_15372 (discard mark9_12032 ready9_12032 pos9 row10_15372 viable10_15372) (
  .drop row10_15376 (discard mark9_12032 ready9_12032 pos9 row10_15376 viable10_15376) (
  .drop row10_15392 (discard mark9_12032 ready9_12032 pos9 row10_15392 viable10_15392) (
  .drop row10_15396 (discard mark9_12032 ready9_12032 pos9 row10_15396 viable10_15396) (
  .drop row10_15400 (discard mark9_12032 ready9_12032 pos9 row10_15400 viable10_15400) (
  .drop row10_15404 (discard mark9_12032 ready9_12032 pos9 row10_15404 viable10_15404) (
  .drop row10_15408 (discard mark9_12032 ready9_12032 pos9 row10_15408 viable10_15408) (
  .drop row10_15424 (discard mark9_12032 ready9_12032 pos9 row10_15424 viable10_15424) (
  .drop row10_15428 (discard mark9_12032 ready9_12032 pos9 row10_15428 viable10_15428) (
  .drop row10_15440 (discard mark9_12032 ready9_12032 pos9 row10_15440 viable10_15440) (
  .drop row10_15444 (discard mark9_12032 ready9_12032 pos9 row10_15444 viable10_15444) (
  .drop row10_15488 (discard mark9_12032 ready9_12032 pos9 row10_15488 viable10_15488) (
  .drop row10_15496 (discard mark9_12032 ready9_12032 pos9 row10_15496 viable10_15496) (
  .drop row10_15504 (discard mark9_12032 ready9_12032 pos9 row10_15504 viable10_15504) (
  .drop row10_15508 (discard mark9_12032 ready9_12032 pos9 row10_15508 viable10_15508) (
  .drop row10_15512 (discard mark9_12032 ready9_12032 pos9 row10_15512 viable10_15512) (
  .drop row10_15516 (discard mark9_12032 ready9_12032 pos9 row10_15516 viable10_15516) (
  .drop row10_15552 (discard mark9_12032 ready9_12032 pos9 row10_15552 viable10_15552) (
  .drop row10_15556 (discard mark9_12032 ready9_12032 pos9 row10_15556 viable10_15556) (
  .drop row10_15568 (discard mark9_12032 ready9_12032 pos9 row10_15568 viable10_15568) (
  .drop row10_15572 (discard mark9_12032 ready9_12032 pos9 row10_15572 viable10_15572) (
  .drop row10_15584 (discard mark9_12032 ready9_12032 pos9 row10_15584 viable10_15584) (
  .drop row10_15588 (discard mark9_12032 ready9_12032 pos9 row10_15588 viable10_15588) (
  .drop row10_15600 (discard mark9_12032 ready9_12032 pos9 row10_15600 viable10_15600) (
  .drop row10_15604 (discard mark9_12032 ready9_12032 pos9 row10_15604 viable10_15604) (
  .drop row10_15872 (discard mark9_12032 ready9_12032 pos9 row10_15872 viable10_15872) (
  .drop row10_15876 (discard mark9_12032 ready9_12032 pos9 row10_15876 viable10_15876) (
  .drop row10_15880 (discard mark9_12032 ready9_12032 pos9 row10_15880 viable10_15880) (
  .drop row10_15884 (discard mark9_12032 ready9_12032 pos9 row10_15884 viable10_15884) (
  .drop row10_15888 (discard mark9_12032 ready9_12032 pos9 row10_15888 viable10_15888) (
  .drop row10_15908 (discard mark9_12032 ready9_12032 pos9 row10_15908 viable10_15908) (
  .drop row10_15916 (discard mark9_12032 ready9_12032 pos9 row10_15916 viable10_15916) (
  .drop row10_15920 (discard mark9_12032 ready9_12032 pos9 row10_15920 viable10_15920) (
  .drop row10_15952 (discard mark9_12032 ready9_12032 pos9 row10_15952 viable10_15952) (
  .drop row10_15956 (discard mark9_12032 ready9_12032 pos9 row10_15956 viable10_15956) (
  .drop row10_16000 (discard mark9_12032 ready9_12032 pos9 row10_16000 viable10_16000) (
  .drop row10_16008 (discard mark9_12032 ready9_12032 pos9 row10_16008 viable10_16008) (
  .drop row10_16016 (discard mark9_12032 ready9_12032 pos9 row10_16016 viable10_16016) (
  .drop row10_16020 (discard mark9_12032 ready9_12032 pos9 row10_16020 viable10_16020) (
  .drop row10_16024 (discard mark9_12032 ready9_12032 pos9 row10_16024 viable10_16024) (
  .drop row10_16028 (discard mark9_12032 ready9_12032 pos9 row10_16028 viable10_16028) (
  .drop row10_16080 (discard mark9_12032 ready9_12032 pos9 row10_16080 viable10_16080) (
  .drop row10_16084 (discard mark9_12032 ready9_12032 pos9 row10_16084 viable10_16084) (
  .drop row10_16116 (discard mark9_12032 ready9_12032 pos9 row10_16116 viable10_16116) (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem step9_12032 : Step [4,2,1,1,1] r9_12032 [r10_15104] :=
  step mark9_12032 ready9_12032 pos9 fibres9_12032 pick9_12032

theorem fibres9_12036 : BasisBlock [4,2,1,1,1] 1 r9_12036 bases10_12036 :=
  Index.block mark9_12036 ready9_12036 pos9 viable9_12036 moves9_12036
    (fun _ ha => sub9_12036 ha) good9_12036 pass9_12036

theorem pick9_12036 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_12036 bases10_12036 [] :=
  .drop row10_16128 (discard mark9_12036 ready9_12036 pos9 row10_16128 viable10_16128) (
  .drop row10_16132 (discard mark9_12036 ready9_12036 pos9 row10_16132 viable10_16132) (
  .drop row10_16140 (discard mark9_12036 ready9_12036 pos9 row10_16140 viable10_16140) (
  .drop row10_16144 (discard mark9_12036 ready9_12036 pos9 row10_16144 viable10_16144) (
  .drop row10_16164 (discard mark9_12036 ready9_12036 pos9 row10_16164 viable10_16164) (
  .drop row10_16176 (discard mark9_12036 ready9_12036 pos9 row10_16176 viable10_16176) (
  .drop row10_16208 (discard mark9_12036 ready9_12036 pos9 row10_16208 viable10_16208) (
  .drop row10_16256 (discard mark9_12036 ready9_12036 pos9 row10_16256 viable10_16256) (
  .drop row10_16272 (discard mark9_12036 ready9_12036 pos9 row10_16272 viable10_16272) (
  .drop row10_16276 (discard mark9_12036 ready9_12036 pos9 row10_16276 viable10_16276) (
  .drop row10_16280 (discard mark9_12036 ready9_12036 pos9 row10_16280 viable10_16280) (
  .drop row10_16284 (discard mark9_12036 ready9_12036 pos9 row10_16284 viable10_16284) (
  .drop row10_16336 (discard mark9_12036 ready9_12036 pos9 row10_16336 viable10_16336) (
  .drop row10_16340 (discard mark9_12036 ready9_12036 pos9 row10_16340 viable10_16340) (
  .drop row10_16372 (discard mark9_12036 ready9_12036 pos9 row10_16372 viable10_16372) (
  .drop row10_16384 (discard mark9_12036 ready9_12036 pos9 row10_16384 viable10_16384) (
  .drop row10_16388 (discard mark9_12036 ready9_12036 pos9 row10_16388 viable10_16388) (
  .drop row10_16392 (discard mark9_12036 ready9_12036 pos9 row10_16392 viable10_16392) (
  .drop row10_16396 (discard mark9_12036 ready9_12036 pos9 row10_16396 viable10_16396) (
  .drop row10_16400 (discard mark9_12036 ready9_12036 pos9 row10_16400 viable10_16400) (
  .drop row10_16416 (discard mark9_12036 ready9_12036 pos9 row10_16416 viable10_16416) (
  .drop row10_16420 (discard mark9_12036 ready9_12036 pos9 row10_16420 viable10_16420) (
  .drop row10_16424 (discard mark9_12036 ready9_12036 pos9 row10_16424 viable10_16424) (
  .drop row10_16428 (discard mark9_12036 ready9_12036 pos9 row10_16428 viable10_16428) (
  .drop row10_16432 (discard mark9_12036 ready9_12036 pos9 row10_16432 viable10_16432) (
  .drop row10_16448 (discard mark9_12036 ready9_12036 pos9 row10_16448 viable10_16448) (
  .drop row10_16452 (discard mark9_12036 ready9_12036 pos9 row10_16452 viable10_16452) (
  .drop row10_16464 (discard mark9_12036 ready9_12036 pos9 row10_16464 viable10_16464) (
  .drop row10_16468 (discard mark9_12036 ready9_12036 pos9 row10_16468 viable10_16468) (
  .drop row10_16512 (discard mark9_12036 ready9_12036 pos9 row10_16512 viable10_16512) (
  .drop row10_16520 (discard mark9_12036 ready9_12036 pos9 row10_16520 viable10_16520) (
  .drop row10_16528 (discard mark9_12036 ready9_12036 pos9 row10_16528 viable10_16528) (
  .drop row10_16532 (discard mark9_12036 ready9_12036 pos9 row10_16532 viable10_16532) (
  .drop row10_16536 (discard mark9_12036 ready9_12036 pos9 row10_16536 viable10_16536) (
  .drop row10_16540 (discard mark9_12036 ready9_12036 pos9 row10_16540 viable10_16540) (
  .drop row10_16576 (discard mark9_12036 ready9_12036 pos9 row10_16576 viable10_16576) (
  .drop row10_16580 (discard mark9_12036 ready9_12036 pos9 row10_16580 viable10_16580) (
  .drop row10_16592 (discard mark9_12036 ready9_12036 pos9 row10_16592 viable10_16592) (
  .drop row10_16596 (discard mark9_12036 ready9_12036 pos9 row10_16596 viable10_16596) (
  .drop row10_16608 (discard mark9_12036 ready9_12036 pos9 row10_16608 viable10_16608) (
  .drop row10_16612 (discard mark9_12036 ready9_12036 pos9 row10_16612 viable10_16612) (
  .drop row10_16624 (discard mark9_12036 ready9_12036 pos9 row10_16624 viable10_16624) (
  .drop row10_16628 (discard mark9_12036 ready9_12036 pos9 row10_16628 viable10_16628) (
  .drop row10_16896 (discard mark9_12036 ready9_12036 pos9 row10_16896 viable10_16896) (
  .drop row10_16900 (discard mark9_12036 ready9_12036 pos9 row10_16900 viable10_16900) (
  .drop row10_16908 (discard mark9_12036 ready9_12036 pos9 row10_16908 viable10_16908) (
  .drop row10_16912 (discard mark9_12036 ready9_12036 pos9 row10_16912 viable10_16912) (
  .drop row10_16932 (discard mark9_12036 ready9_12036 pos9 row10_16932 viable10_16932) (
  .drop row10_16944 (discard mark9_12036 ready9_12036 pos9 row10_16944 viable10_16944) (
  .drop row10_16976 (discard mark9_12036 ready9_12036 pos9 row10_16976 viable10_16976) (
  .drop row10_17024 (discard mark9_12036 ready9_12036 pos9 row10_17024 viable10_17024) (
  .drop row10_17040 (discard mark9_12036 ready9_12036 pos9 row10_17040 viable10_17040) (
  .drop row10_17044 (discard mark9_12036 ready9_12036 pos9 row10_17044 viable10_17044) (
  .drop row10_17048 (discard mark9_12036 ready9_12036 pos9 row10_17048 viable10_17048) (
  .drop row10_17052 (discard mark9_12036 ready9_12036 pos9 row10_17052 viable10_17052) (
  .drop row10_17104 (discard mark9_12036 ready9_12036 pos9 row10_17104 viable10_17104) (
  .drop row10_17108 (discard mark9_12036 ready9_12036 pos9 row10_17108 viable10_17108) (
  .drop row10_17140 (discard mark9_12036 ready9_12036 pos9 row10_17140 viable10_17140) (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem step9_12036 : Step [4,2,1,1,1] r9_12036 [] :=
  step mark9_12036 ready9_12036 pos9 fibres9_12036 pick9_12036

theorem fibres9_12048 : BasisBlock [4,2,1,1,1] 1 r9_12048 bases10_12048 :=
  Index.block mark9_12048 ready9_12048 pos9 viable9_12048 moves9_12048
    (fun _ ha => sub9_12048 ha) good9_12048 pass9_12048

theorem pick9_12048 : Pick [4,2,1,1,1] (growsLayer 8 1) r9_12048 bases10_12048 [] :=
  .drop row10_17152 (discard mark9_12048 ready9_12048 pos9 row10_17152 viable10_17152) (
  .drop row10_17156 (discard mark9_12048 ready9_12048 pos9 row10_17156 viable10_17156) (
  .drop row10_17160 (discard mark9_12048 ready9_12048 pos9 row10_17160 viable10_17160) (
  .drop row10_17164 (discard mark9_12048 ready9_12048 pos9 row10_17164 viable10_17164) (
  .drop row10_17168 (discard mark9_12048 ready9_12048 pos9 row10_17168 viable10_17168) (
  .drop row10_17172 (discard mark9_12048 ready9_12048 pos9 row10_17172 viable10_17172) (
  .drop row10_17184 (discard mark9_12048 ready9_12048 pos9 row10_17184 viable10_17184) (
  .drop row10_17188 (discard mark9_12048 ready9_12048 pos9 row10_17188 viable10_17188) (
  .drop row10_17192 (discard mark9_12048 ready9_12048 pos9 row10_17192 viable10_17192) (
  .drop row10_17196 (discard mark9_12048 ready9_12048 pos9 row10_17196 viable10_17196) (
  .drop row10_17200 (discard mark9_12048 ready9_12048 pos9 row10_17200 viable10_17200) (
  .drop row10_17204 (discard mark9_12048 ready9_12048 pos9 row10_17204 viable10_17204) (
  .drop row10_17216 (discard mark9_12048 ready9_12048 pos9 row10_17216 viable10_17216) (
  .drop row10_17220 (discard mark9_12048 ready9_12048 pos9 row10_17220 viable10_17220) (
  .drop row10_17224 (discard mark9_12048 ready9_12048 pos9 row10_17224 viable10_17224) (
  .drop row10_17228 (discard mark9_12048 ready9_12048 pos9 row10_17228 viable10_17228) (
  .drop row10_17232 (discard mark9_12048 ready9_12048 pos9 row10_17232 viable10_17232) (
  .drop row10_17236 (discard mark9_12048 ready9_12048 pos9 row10_17236 viable10_17236) (
  .drop row10_17240 (discard mark9_12048 ready9_12048 pos9 row10_17240 viable10_17240) (
  .drop row10_17244 (discard mark9_12048 ready9_12048 pos9 row10_17244 viable10_17244) (
  .drop row10_17408 (discard mark9_12048 ready9_12048 pos9 row10_17408 viable10_17408) (
  .drop row10_17412 (discard mark9_12048 ready9_12048 pos9 row10_17412 viable10_17412) (
  .drop row10_17416 (discard mark9_12048 ready9_12048 pos9 row10_17416 viable10_17416) (
  .drop row10_17420 (discard mark9_12048 ready9_12048 pos9 row10_17420 viable10_17420) (
  .drop row10_17424 (discard mark9_12048 ready9_12048 pos9 row10_17424 viable10_17424) (
  .drop row10_17428 (discard mark9_12048 ready9_12048 pos9 row10_17428 viable10_17428) (
  .drop row10_17440 (discard mark9_12048 ready9_12048 pos9 row10_17440 viable10_17440) (
  .drop row10_17444 (discard mark9_12048 ready9_12048 pos9 row10_17444 viable10_17444) (
  .drop row10_17448 (discard mark9_12048 ready9_12048 pos9 row10_17448 viable10_17448) (
  .drop row10_17452 (discard mark9_12048 ready9_12048 pos9 row10_17452 viable10_17452) (
  .drop row10_17456 (discard mark9_12048 ready9_12048 pos9 row10_17456 viable10_17456) (
  .drop row10_17460 (discard mark9_12048 ready9_12048 pos9 row10_17460 viable10_17460) (
  .drop row10_17472 (discard mark9_12048 ready9_12048 pos9 row10_17472 viable10_17472) (
  .drop row10_17476 (discard mark9_12048 ready9_12048 pos9 row10_17476 viable10_17476) (
  .drop row10_17480 (discard mark9_12048 ready9_12048 pos9 row10_17480 viable10_17480) (
  .drop row10_17484 (discard mark9_12048 ready9_12048 pos9 row10_17484 viable10_17484) (
  .drop row10_17488 (discard mark9_12048 ready9_12048 pos9 row10_17488 viable10_17488) (
  .drop row10_17492 (discard mark9_12048 ready9_12048 pos9 row10_17492 viable10_17492) (
  .drop row10_17496 (discard mark9_12048 ready9_12048 pos9 row10_17496 viable10_17496) (
  .drop row10_17500 (discard mark9_12048 ready9_12048 pos9 row10_17500 viable10_17500) (
  .drop row10_17536 (discard mark9_12048 ready9_12048 pos9 row10_17536 viable10_17536) (
  .drop row10_17540 (discard mark9_12048 ready9_12048 pos9 row10_17540 viable10_17540) (
  .drop row10_17544 (discard mark9_12048 ready9_12048 pos9 row10_17544 viable10_17544) (
  .drop row10_17548 (discard mark9_12048 ready9_12048 pos9 row10_17548 viable10_17548) (
  .drop row10_17552 (discard mark9_12048 ready9_12048 pos9 row10_17552 viable10_17552) (
  .drop row10_17556 (discard mark9_12048 ready9_12048 pos9 row10_17556 viable10_17556) (
  .drop row10_17560 (discard mark9_12048 ready9_12048 pos9 row10_17560 viable10_17560) (
  .drop row10_17564 (discard mark9_12048 ready9_12048 pos9 row10_17564 viable10_17564) (
  .drop row10_17600 (discard mark9_12048 ready9_12048 pos9 row10_17600 viable10_17600) (
  .drop row10_17604 (discard mark9_12048 ready9_12048 pos9 row10_17604 viable10_17604) (
  .drop row10_17616 (discard mark9_12048 ready9_12048 pos9 row10_17616 viable10_17616) (
  .drop row10_17620 (discard mark9_12048 ready9_12048 pos9 row10_17620 viable10_17620) (
  .drop row10_17624 (discard mark9_12048 ready9_12048 pos9 row10_17624 viable10_17624) (
  .drop row10_17628 (discard mark9_12048 ready9_12048 pos9 row10_17628 viable10_17628) (
  .drop row10_17632 (discard mark9_12048 ready9_12048 pos9 row10_17632 viable10_17632) (
  .drop row10_17636 (discard mark9_12048 ready9_12048 pos9 row10_17636 viable10_17636) (
  .drop row10_17648 (discard mark9_12048 ready9_12048 pos9 row10_17648 viable10_17648) (
  .drop row10_17652 (discard mark9_12048 ready9_12048 pos9 row10_17652 viable10_17652) (
  .drop row10_17656 (discard mark9_12048 ready9_12048 pos9 row10_17656 viable10_17656) (
  .drop row10_17660 (discard mark9_12048 ready9_12048 pos9 row10_17660 viable10_17660) (
  .drop row10_17920 (discard mark9_12048 ready9_12048 pos9 row10_17920 viable10_17920) (
  .drop row10_17924 (discard mark9_12048 ready9_12048 pos9 row10_17924 viable10_17924) (
  .drop row10_17928 (discard mark9_12048 ready9_12048 pos9 row10_17928 viable10_17928) (
  .drop row10_17932 (discard mark9_12048 ready9_12048 pos9 row10_17932 viable10_17932) (
  .drop row10_17936 (discard mark9_12048 ready9_12048 pos9 row10_17936 viable10_17936) (
  .drop row10_17940 (discard mark9_12048 ready9_12048 pos9 row10_17940 viable10_17940) (
  .drop row10_17952 (discard mark9_12048 ready9_12048 pos9 row10_17952 viable10_17952) (
  .drop row10_17956 (discard mark9_12048 ready9_12048 pos9 row10_17956 viable10_17956) (
  .drop row10_17960 (discard mark9_12048 ready9_12048 pos9 row10_17960 viable10_17960) (
  .drop row10_17964 (discard mark9_12048 ready9_12048 pos9 row10_17964 viable10_17964) (
  .drop row10_17968 (discard mark9_12048 ready9_12048 pos9 row10_17968 viable10_17968) (
  .drop row10_17972 (discard mark9_12048 ready9_12048 pos9 row10_17972 viable10_17972) (
  .drop row10_17984 (discard mark9_12048 ready9_12048 pos9 row10_17984 viable10_17984) (
  .drop row10_17988 (discard mark9_12048 ready9_12048 pos9 row10_17988 viable10_17988) (
  .drop row10_17992 (discard mark9_12048 ready9_12048 pos9 row10_17992 viable10_17992) (
  .drop row10_17996 (discard mark9_12048 ready9_12048 pos9 row10_17996 viable10_17996) (
  .drop row10_18000 (discard mark9_12048 ready9_12048 pos9 row10_18000 viable10_18000) (
  .drop row10_18004 (discard mark9_12048 ready9_12048 pos9 row10_18004 viable10_18004) (
  .drop row10_18008 (discard mark9_12048 ready9_12048 pos9 row10_18008 viable10_18008) (
  .drop row10_18012 (discard mark9_12048 ready9_12048 pos9 row10_18012 viable10_18012) (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem step9_12048 : Step [4,2,1,1,1] r9_12048 [] :=
  step mark9_12048 ready9_12048 pos9 fibres9_12048 pick9_12048


end Gruppen2048.Flat
