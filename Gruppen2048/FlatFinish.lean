module

public import Gruppen2048.FlatBridge
public import Gruppen2048.FlatMiddle
public import Gruppen2048.FlatBright
public import Gruppen2048.FlatExact

@[expose] public section

namespace Gruppen2048.Flat

open PC PC.Mark PC.FourTwo
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

def plain9 : List Code := [r9_0, r9_1, r9_32, r9_33, r9_34, r9_64, r9_224, r9_256, r9_257, r9_288, r9_289, r9_290, r9_320, r9_480, r9_512, r9_513, r9_544, r9_545, r9_546, r9_576, r9_736, r9_768, r9_769, r9_800, r9_801, r9_802, r9_832, r9_992, r9_1024, r9_1028, r9_1032, r9_1056, r9_1064, r9_1068, r9_1072, r9_1088, r9_1092, r9_1248, r9_1252, r9_1280, r9_1284, r9_1288, r9_1312, r9_1320, r9_1324, r9_1328, r9_1344, r9_1348, r9_1504, r9_1508, r9_1536, r9_1540, r9_1544, r9_1568, r9_1576, r9_1580, r9_1584, r9_1600, r9_1604, r9_1760, r9_1764, r9_2048, r9_2056, r9_2080, r9_2088, r9_2096, r9_2112, r9_2272, r9_2304, r9_2312, r9_2336, r9_2344, r9_2352, r9_2368, r9_2528, r9_2560, r9_2568, r9_2592, r9_2600, r9_2608, r9_2624, r9_2784, r9_3072, r9_3076, r9_3088, r9_3136, r9_3140, r9_3152, r9_3200, r9_3216, r9_3220, r9_3264, r9_3280, r9_3284, r9_3328, r9_3332, r9_3344, r9_3392, r9_3396, r9_3408, r9_3456, r9_3472, r9_3476, r9_3520, r9_3536, r9_3540, r9_3584, r9_3588, r9_3600, r9_3616, r9_3620, r9_3632, r9_3648, r9_3652, r9_3664, r9_3712, r9_3728, r9_3732, r9_3776, r9_3792, r9_3796, r9_3808, r9_3824, r9_3828, r9_12032, r9_12033, r9_12034, r9_12036, r9_12037, r9_12038, r9_12048, r9_12049, r9_12050, r9_12160, r9_12162, r9_12163, r9_12176, r9_12178, r9_12179, r9_12180, r9_12182, r9_12183, r9_12288, r9_12289, r9_12290, r9_12292, r9_12293, r9_12294, r9_12304, r9_12305, r9_12306, r9_12416, r9_12418, r9_12419, r9_12432, r9_12434, r9_12435, r9_12436, r9_12438, r9_12439, r9_12800, r9_12801, r9_12802, r9_12804, r9_12805, r9_12806, r9_12816, r9_12817, r9_12818, r9_12928, r9_12930, r9_12931, r9_12944, r9_12946, r9_12947, r9_12948, r9_12950, r9_12951]

theorem plain9_eq : final9.filter (fun r => !long r) = plain9 := by decide +kernel

theorem pool9 : Pool 4 2 1 plain9 := by
  rw [← plain9_eq]
  exact pool stage9 apart9 le_rfl all9

private theorem positive9 : 0 < [4,2,1,1,1].length := by decide +kernel

theorem middle : Steps [4,2,1,1,1] plain9 live10 :=
  Steps.cons step9_0 (
  Steps.cons step9_1 (
  Steps.cons (barren ready9_32 positive9 viable9_32) (
  Steps.cons (barren ready9_33 positive9 viable9_33) (
  Steps.cons (barren ready9_34 positive9 viable9_34) (
  Steps.cons (barren ready9_64 positive9 viable9_64) (
  Steps.cons (barren ready9_224 positive9 viable9_224) (
  Steps.cons (barren ready9_256 positive9 viable9_256) (
  Steps.cons (barren ready9_257 positive9 viable9_257) (
  Steps.cons (barren ready9_288 positive9 viable9_288) (
  Steps.cons (barren ready9_289 positive9 viable9_289) (
  Steps.cons (barren ready9_290 positive9 viable9_290) (
  Steps.cons (barren ready9_320 positive9 viable9_320) (
  Steps.cons (barren ready9_480 positive9 viable9_480) (
  Steps.cons step9_512 (
  Steps.cons step9_513 (
  Steps.cons (barren ready9_544 positive9 viable9_544) (
  Steps.cons (barren ready9_545 positive9 viable9_545) (
  Steps.cons (barren ready9_546 positive9 viable9_546) (
  Steps.cons (barren ready9_576 positive9 viable9_576) (
  Steps.cons (barren ready9_736 positive9 viable9_736) (
  Steps.cons (barren ready9_768 positive9 viable9_768) (
  Steps.cons (barren ready9_769 positive9 viable9_769) (
  Steps.cons (barren ready9_800 positive9 viable9_800) (
  Steps.cons (barren ready9_801 positive9 viable9_801) (
  Steps.cons (barren ready9_802 positive9 viable9_802) (
  Steps.cons (barren ready9_832 positive9 viable9_832) (
  Steps.cons (barren ready9_992 positive9 viable9_992) (
  Steps.cons step9_1024 (
  Steps.cons step9_1028 (
  Steps.cons step9_1032 (
  Steps.cons (barren ready9_1056 positive9 viable9_1056) (
  Steps.cons (barren ready9_1064 positive9 viable9_1064) (
  Steps.cons (barren ready9_1068 positive9 viable9_1068) (
  Steps.cons (barren ready9_1072 positive9 viable9_1072) (
  Steps.cons (barren ready9_1088 positive9 viable9_1088) (
  Steps.cons (barren ready9_1092 positive9 viable9_1092) (
  Steps.cons (barren ready9_1248 positive9 viable9_1248) (
  Steps.cons (barren ready9_1252 positive9 viable9_1252) (
  Steps.cons (barren ready9_1280 positive9 viable9_1280) (
  Steps.cons (barren ready9_1284 positive9 viable9_1284) (
  Steps.cons (barren ready9_1288 positive9 viable9_1288) (
  Steps.cons (barren ready9_1312 positive9 viable9_1312) (
  Steps.cons (barren ready9_1320 positive9 viable9_1320) (
  Steps.cons (barren ready9_1324 positive9 viable9_1324) (
  Steps.cons (barren ready9_1328 positive9 viable9_1328) (
  Steps.cons (barren ready9_1344 positive9 viable9_1344) (
  Steps.cons (barren ready9_1348 positive9 viable9_1348) (
  Steps.cons (barren ready9_1504 positive9 viable9_1504) (
  Steps.cons (barren ready9_1508 positive9 viable9_1508) (
  Steps.cons (barren ready9_1536 positive9 viable9_1536) (
  Steps.cons (barren ready9_1540 positive9 viable9_1540) (
  Steps.cons (barren ready9_1544 positive9 viable9_1544) (
  Steps.cons (barren ready9_1568 positive9 viable9_1568) (
  Steps.cons (barren ready9_1576 positive9 viable9_1576) (
  Steps.cons (barren ready9_1580 positive9 viable9_1580) (
  Steps.cons (barren ready9_1584 positive9 viable9_1584) (
  Steps.cons (barren ready9_1600 positive9 viable9_1600) (
  Steps.cons (barren ready9_1604 positive9 viable9_1604) (
  Steps.cons (barren ready9_1760 positive9 viable9_1760) (
  Steps.cons (barren ready9_1764 positive9 viable9_1764) (
  Steps.cons (barren ready9_2048 positive9 viable9_2048) (
  Steps.cons (barren ready9_2056 positive9 viable9_2056) (
  Steps.cons (barren ready9_2080 positive9 viable9_2080) (
  Steps.cons (barren ready9_2088 positive9 viable9_2088) (
  Steps.cons (barren ready9_2096 positive9 viable9_2096) (
  Steps.cons (barren ready9_2112 positive9 viable9_2112) (
  Steps.cons (barren ready9_2272 positive9 viable9_2272) (
  Steps.cons (barren ready9_2304 positive9 viable9_2304) (
  Steps.cons (barren ready9_2312 positive9 viable9_2312) (
  Steps.cons (barren ready9_2336 positive9 viable9_2336) (
  Steps.cons (barren ready9_2344 positive9 viable9_2344) (
  Steps.cons (barren ready9_2352 positive9 viable9_2352) (
  Steps.cons (barren ready9_2368 positive9 viable9_2368) (
  Steps.cons (barren ready9_2528 positive9 viable9_2528) (
  Steps.cons (barren ready9_2560 positive9 viable9_2560) (
  Steps.cons (barren ready9_2568 positive9 viable9_2568) (
  Steps.cons (barren ready9_2592 positive9 viable9_2592) (
  Steps.cons (barren ready9_2600 positive9 viable9_2600) (
  Steps.cons (barren ready9_2608 positive9 viable9_2608) (
  Steps.cons (barren ready9_2624 positive9 viable9_2624) (
  Steps.cons (barren ready9_2784 positive9 viable9_2784) (
  Steps.cons (barren ready9_3072 positive9 viable9_3072) (
  Steps.cons (barren ready9_3076 positive9 viable9_3076) (
  Steps.cons (barren ready9_3088 positive9 viable9_3088) (
  Steps.cons (barren ready9_3136 positive9 viable9_3136) (
  Steps.cons (barren ready9_3140 positive9 viable9_3140) (
  Steps.cons (barren ready9_3152 positive9 viable9_3152) (
  Steps.cons (barren ready9_3200 positive9 viable9_3200) (
  Steps.cons (barren ready9_3216 positive9 viable9_3216) (
  Steps.cons (barren ready9_3220 positive9 viable9_3220) (
  Steps.cons (barren ready9_3264 positive9 viable9_3264) (
  Steps.cons (barren ready9_3280 positive9 viable9_3280) (
  Steps.cons (barren ready9_3284 positive9 viable9_3284) (
  Steps.cons (barren ready9_3328 positive9 viable9_3328) (
  Steps.cons (barren ready9_3332 positive9 viable9_3332) (
  Steps.cons (barren ready9_3344 positive9 viable9_3344) (
  Steps.cons (barren ready9_3392 positive9 viable9_3392) (
  Steps.cons (barren ready9_3396 positive9 viable9_3396) (
  Steps.cons (barren ready9_3408 positive9 viable9_3408) (
  Steps.cons (barren ready9_3456 positive9 viable9_3456) (
  Steps.cons (barren ready9_3472 positive9 viable9_3472) (
  Steps.cons (barren ready9_3476 positive9 viable9_3476) (
  Steps.cons (barren ready9_3520 positive9 viable9_3520) (
  Steps.cons (barren ready9_3536 positive9 viable9_3536) (
  Steps.cons (barren ready9_3540 positive9 viable9_3540) (
  Steps.cons (barren ready9_3584 positive9 viable9_3584) (
  Steps.cons (barren ready9_3588 positive9 viable9_3588) (
  Steps.cons (barren ready9_3600 positive9 viable9_3600) (
  Steps.cons (barren ready9_3616 positive9 viable9_3616) (
  Steps.cons (barren ready9_3620 positive9 viable9_3620) (
  Steps.cons (barren ready9_3632 positive9 viable9_3632) (
  Steps.cons (barren ready9_3648 positive9 viable9_3648) (
  Steps.cons (barren ready9_3652 positive9 viable9_3652) (
  Steps.cons (barren ready9_3664 positive9 viable9_3664) (
  Steps.cons (barren ready9_3712 positive9 viable9_3712) (
  Steps.cons (barren ready9_3728 positive9 viable9_3728) (
  Steps.cons (barren ready9_3732 positive9 viable9_3732) (
  Steps.cons (barren ready9_3776 positive9 viable9_3776) (
  Steps.cons (barren ready9_3792 positive9 viable9_3792) (
  Steps.cons (barren ready9_3796 positive9 viable9_3796) (
  Steps.cons (barren ready9_3808 positive9 viable9_3808) (
  Steps.cons (barren ready9_3824 positive9 viable9_3824) (
  Steps.cons (barren ready9_3828 positive9 viable9_3828) (
  Steps.cons step9_12032 (
  Steps.cons (barren ready9_12033 positive9 viable9_12033) (
  Steps.cons (barren ready9_12034 positive9 viable9_12034) (
  Steps.cons step9_12036 (
  Steps.cons (barren ready9_12037 positive9 viable9_12037) (
  Steps.cons (barren ready9_12038 positive9 viable9_12038) (
  Steps.cons step9_12048 (
  Steps.cons (barren ready9_12049 positive9 viable9_12049) (
  Steps.cons (barren ready9_12050 positive9 viable9_12050) (
  Steps.cons (barren ready9_12160 positive9 viable9_12160) (
  Steps.cons (barren ready9_12162 positive9 viable9_12162) (
  Steps.cons (barren ready9_12163 positive9 viable9_12163) (
  Steps.cons (barren ready9_12176 positive9 viable9_12176) (
  Steps.cons (barren ready9_12178 positive9 viable9_12178) (
  Steps.cons (barren ready9_12179 positive9 viable9_12179) (
  Steps.cons (barren ready9_12180 positive9 viable9_12180) (
  Steps.cons (barren ready9_12182 positive9 viable9_12182) (
  Steps.cons (barren ready9_12183 positive9 viable9_12183) (
  Steps.cons (barren ready9_12288 positive9 viable9_12288) (
  Steps.cons (barren ready9_12289 positive9 viable9_12289) (
  Steps.cons (barren ready9_12290 positive9 viable9_12290) (
  Steps.cons (barren ready9_12292 positive9 viable9_12292) (
  Steps.cons (barren ready9_12293 positive9 viable9_12293) (
  Steps.cons (barren ready9_12294 positive9 viable9_12294) (
  Steps.cons (barren ready9_12304 positive9 viable9_12304) (
  Steps.cons (barren ready9_12305 positive9 viable9_12305) (
  Steps.cons (barren ready9_12306 positive9 viable9_12306) (
  Steps.cons (barren ready9_12416 positive9 viable9_12416) (
  Steps.cons (barren ready9_12418 positive9 viable9_12418) (
  Steps.cons (barren ready9_12419 positive9 viable9_12419) (
  Steps.cons (barren ready9_12432 positive9 viable9_12432) (
  Steps.cons (barren ready9_12434 positive9 viable9_12434) (
  Steps.cons (barren ready9_12435 positive9 viable9_12435) (
  Steps.cons (barren ready9_12436 positive9 viable9_12436) (
  Steps.cons (barren ready9_12438 positive9 viable9_12438) (
  Steps.cons (barren ready9_12439 positive9 viable9_12439) (
  Steps.cons (barren ready9_12800 positive9 viable9_12800) (
  Steps.cons (barren ready9_12801 positive9 viable9_12801) (
  Steps.cons (barren ready9_12802 positive9 viable9_12802) (
  Steps.cons (barren ready9_12804 positive9 viable9_12804) (
  Steps.cons (barren ready9_12805 positive9 viable9_12805) (
  Steps.cons (barren ready9_12806 positive9 viable9_12806) (
  Steps.cons (barren ready9_12816 positive9 viable9_12816) (
  Steps.cons (barren ready9_12817 positive9 viable9_12817) (
  Steps.cons (barren ready9_12818 positive9 viable9_12818) (
  Steps.cons (barren ready9_12928 positive9 viable9_12928) (
  Steps.cons (barren ready9_12930 positive9 viable9_12930) (
  Steps.cons (barren ready9_12931 positive9 viable9_12931) (
  Steps.cons (barren ready9_12944 positive9 viable9_12944) (
  Steps.cons (barren ready9_12946 positive9 viable9_12946) (
  Steps.cons (barren ready9_12947 positive9 viable9_12947) (
  Steps.cons (barren ready9_12948 positive9 viable9_12948) (
  Steps.cons (barren ready9_12950 positive9 viable9_12950) (
  Steps.cons (barren ready9_12951 positive9 viable9_12951) (
  Steps.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem pool10 : Pool 4 2 2 live10 := pool9.next middle

/-- Fünf Einsen, Fall II. -/
theorem exact4211111 : Nat.card (Labels 4 2 3) = 178 :=
  (pool10.count allLast).trans cardLast

theorem period42 : Nat.card (Labels 4 2 3) = Nat.card (Labels 4 2 1) :=
  exact4211111.trans exact42111.symm

/-- Beide Fälle zusammen. -/
theorem exact_4211111 : profileCount [4,2,1,1,1,1,1] = 766 :=
  pilot_iff.mpr period42

end Gruppen2048.Flat
