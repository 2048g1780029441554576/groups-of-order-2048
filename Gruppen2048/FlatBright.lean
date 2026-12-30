module

public import Gruppen2048.FlatOrbit
public import Gruppen2048.PcNoLastPlane
public import Gruppen2048.PcSelectedPairs
public import Gruppen2048.Pc4211111BaseMark0
public import Gruppen2048.Pc4211111BaseMark1
public import Gruppen2048.Pc4211111BaseMark7
public import Gruppen2048.FlatCert10x0
public import Gruppen2048.Pc4211111Action0_0
public import Gruppen2048.Pc4211111Action0_1
public import Gruppen2048.FlatCert10x4608
public import Gruppen2048.Pc4211111Action4608_0
public import Gruppen2048.Pc4211111Action4608_1
public import Gruppen2048.FlatCert10x4612
public import Gruppen2048.Pc4211111Action4612_0
public import Gruppen2048.Pc4211111Action4612_1
public import Gruppen2048.FlatCert10x4616
public import Gruppen2048.Pc4211111Action4616_0
public import Gruppen2048.Pc4211111Action4616_1
public import Gruppen2048.FlatCert10x15104
public import Gruppen2048.Pc4211111Action15104_0
public import Gruppen2048.Pc4211111Action15104_1

@[expose] public section

namespace Gruppen2048.Flat

open PC PC.Mark PC.FourTwo
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem localReady10_0 : Ready [4,2,1,1,1,1] (growsLayer 9 1) r10_0 :=
  row10_0.next_ready mark9_0 ready9_0 (by decide +kernel)

theorem act_0_0 : LineAction r10_0 gen_0_0 pairs_0_0 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_0) hp localReady10_0 viable10_0
    auto_0_0 valid_0_0 mem_0_0 stepsOk_0_0

theorem act_0_1 : LineAction r10_0 gen_0_1 pairs_0_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_1) hp localReady10_0 viable10_0
    auto_0_1 valid_0_1 mem_0_1 stepsOk_0_1

theorem act_0_2 : LineAction r10_0 gen_0_2 pairs_0_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_2) hp localReady10_0 viable10_0
    auto_0_2 valid_0_2 mem_0_2 stepsOk_0_2

theorem act_0_3 : LineAction r10_0 gen_0_3 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_3 valid_0_3 mem_0_3 stepsOk_0_3

theorem act_0_4 : LineAction r10_0 gen_0_4 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_4 valid_0_4 mem_0_3 stepsOk_0_3

theorem act_0_5 : LineAction r10_0 gen_0_5 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_5 valid_0_5 mem_0_3 stepsOk_0_3

theorem act_0_6 : LineAction r10_0 gen_0_6 pairs_0_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_4) hp localReady10_0 viable10_0
    auto_0_6 valid_0_6 mem_0_4 stepsOk_0_4

theorem act_0_7 : LineAction r10_0 gen_0_7 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_7 valid_0_7 mem_0_3 stepsOk_0_3

theorem act_0_8 : LineAction r10_0 gen_0_8 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_8 valid_0_8 mem_0_3 stepsOk_0_3

theorem act_0_9 : LineAction r10_0 gen_0_9 pairs_0_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_3) hp localReady10_0 viable10_0
    auto_0_9 valid_0_9 mem_0_3 stepsOk_0_3

theorem act_0_10 : LineAction r10_0 gen_0_10 pairs_0_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_5) hp localReady10_0 viable10_0
    auto_0_10 valid_0_10 mem_0_5 stepsOk_0_5

theorem act_0_11 : LineAction r10_0 gen_0_11 pairs_0_6 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_6) hp localReady10_0 viable10_0
    auto_0_11 valid_0_11 mem_0_6 stepsOk_0_6

theorem act_0_12 : LineAction r10_0 gen_0_12 pairs_0_7 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_0.sound
  exact lineAction_selected (qs := start_0_7) hp localReady10_0 viable10_0
    auto_0_12 valid_0_12 mem_0_7 stepsOk_0_7

noncomputable def actions10_0 : LineTable := [pairs_0_0, pairs_0_1, pairs_0_2, pairs_0_3, pairs_0_3, pairs_0_3, pairs_0_4, pairs_0_3, pairs_0_3, pairs_0_3, pairs_0_5, pairs_0_6, pairs_0_7]


theorem moves10_0 : LineActions r10_0 gs10_0 actions10_0 :=
  List.Forall₂.cons act_0_0 (
  List.Forall₂.cons act_0_1 (
  List.Forall₂.cons act_0_2 (
  List.Forall₂.cons act_0_3 (
  List.Forall₂.cons act_0_4 (
  List.Forall₂.cons act_0_5 (
  List.Forall₂.cons act_0_6 (
  List.Forall₂.cons act_0_7 (
  List.Forall₂.cons act_0_8 (
  List.Forall₂.cons act_0_9 (
  List.Forall₂.cons act_0_10 (
  List.Forall₂.cons act_0_11 (
  List.Forall₂.cons act_0_12 (
  List.Forall₂.nil)))))))))))))

theorem sub10_0 : ∀ a ∈ actions10_0, a ∈ small10_0 := by
  have hs : actions10_0 ⊆ small10_0 := by decide +kernel
  exact fun _ ha => hs ha

theorem good10_0 : GoodActions r10_0 small10_0 := by
  intro a ha
  simp only [small10_0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,auto_0_0,act_0_0⟩
  · exact ⟨_,_,auto_0_1,act_0_1⟩
  · exact ⟨_,_,auto_0_2,act_0_2⟩
  · exact ⟨_,_,auto_0_3,act_0_3⟩
  · exact ⟨_,_,auto_0_6,act_0_6⟩
  · exact ⟨_,_,auto_0_10,act_0_10⟩
  · exact ⟨_,_,auto_0_11,act_0_11⟩
  · exact ⟨_,_,auto_0_12,act_0_12⟩

theorem fibres10_0 : BasisBlock [4,2,1,1,1,1] 1 r10_0 (singleBases reps10_0) :=
  Index.block mark10_0 localReady10_0 (by decide +kernel) viable10_0
    moves10_0 sub10_0 good10_0 pass10_0

theorem localReady10_4608 : Ready [4,2,1,1,1,1] (growsLayer 9 1) r10_4608 :=
  row10_4608.next_ready mark9_1024 ready9_1024 (by decide +kernel)

theorem act_4608_0 : LineAction r10_4608 gen_4608_0 pairs_4608_0 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_0) hp localReady10_4608 viable10_4608
    auto_4608_0 valid_4608_0 mem_4608_0 stepsOk_4608_0

theorem act_4608_1 : LineAction r10_4608 gen_4608_1 pairs_4608_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_1) hp localReady10_4608 viable10_4608
    auto_4608_1 valid_4608_1 mem_4608_1 stepsOk_4608_1

theorem act_4608_2 : LineAction r10_4608 gen_4608_2 pairs_4608_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_2) hp localReady10_4608 viable10_4608
    auto_4608_2 valid_4608_2 mem_4608_2 stepsOk_4608_2

theorem act_4608_3 : LineAction r10_4608 gen_4608_3 pairs_4608_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_3) hp localReady10_4608 viable10_4608
    auto_4608_3 valid_4608_3 mem_4608_3 stepsOk_4608_3

theorem act_4608_4 : LineAction r10_4608 gen_4608_4 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_4 valid_4608_4 mem_4608_4 stepsOk_4608_4

theorem act_4608_5 : LineAction r10_4608 gen_4608_5 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_5 valid_4608_5 mem_4608_4 stepsOk_4608_4

theorem act_4608_6 : LineAction r10_4608 gen_4608_6 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_6 valid_4608_6 mem_4608_4 stepsOk_4608_4

theorem act_4608_7 : LineAction r10_4608 gen_4608_7 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_7 valid_4608_7 mem_4608_4 stepsOk_4608_4

theorem act_4608_8 : LineAction r10_4608 gen_4608_8 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_8 valid_4608_8 mem_4608_4 stepsOk_4608_4

theorem act_4608_9 : LineAction r10_4608 gen_4608_9 pairs_4608_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_4) hp localReady10_4608 viable10_4608
    auto_4608_9 valid_4608_9 mem_4608_4 stepsOk_4608_4

theorem act_4608_10 : LineAction r10_4608 gen_4608_10 pairs_4608_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_5) hp localReady10_4608 viable10_4608
    auto_4608_10 valid_4608_10 mem_4608_5 stepsOk_4608_5

theorem act_4608_11 : LineAction r10_4608 gen_4608_11 pairs_4608_6 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4608.sound
  exact lineAction_selected (qs := start_4608_6) hp localReady10_4608 viable10_4608
    auto_4608_11 valid_4608_11 mem_4608_6 stepsOk_4608_6

noncomputable def actions10_4608 : LineTable := [pairs_4608_0, pairs_4608_1, pairs_4608_2, pairs_4608_3, pairs_4608_4, pairs_4608_4, pairs_4608_4, pairs_4608_4, pairs_4608_4, pairs_4608_4, pairs_4608_5, pairs_4608_6]


theorem moves10_4608 : LineActions r10_4608 gs10_4608 actions10_4608 :=
  List.Forall₂.cons act_4608_0 (
  List.Forall₂.cons act_4608_1 (
  List.Forall₂.cons act_4608_2 (
  List.Forall₂.cons act_4608_3 (
  List.Forall₂.cons act_4608_4 (
  List.Forall₂.cons act_4608_5 (
  List.Forall₂.cons act_4608_6 (
  List.Forall₂.cons act_4608_7 (
  List.Forall₂.cons act_4608_8 (
  List.Forall₂.cons act_4608_9 (
  List.Forall₂.cons act_4608_10 (
  List.Forall₂.cons act_4608_11 (
  List.Forall₂.nil))))))))))))

theorem sub10_4608 : ∀ a ∈ actions10_4608, a ∈ small10_4608 := by
  have hs : actions10_4608 ⊆ small10_4608 := by decide +kernel
  exact fun _ ha => hs ha

theorem good10_4608 : GoodActions r10_4608 small10_4608 := by
  intro a ha
  simp only [small10_4608, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,auto_4608_0,act_4608_0⟩
  · exact ⟨_,_,auto_4608_1,act_4608_1⟩
  · exact ⟨_,_,auto_4608_2,act_4608_2⟩
  · exact ⟨_,_,auto_4608_3,act_4608_3⟩
  · exact ⟨_,_,auto_4608_4,act_4608_4⟩
  · exact ⟨_,_,auto_4608_10,act_4608_10⟩
  · exact ⟨_,_,auto_4608_11,act_4608_11⟩

theorem fibres10_4608 : BasisBlock [4,2,1,1,1,1] 1 r10_4608 (singleBases reps10_4608) :=
  Index.block mark10_4608 localReady10_4608 (by decide +kernel) viable10_4608
    moves10_4608 sub10_4608 good10_4608 pass10_4608

theorem localReady10_4612 : Ready [4,2,1,1,1,1] (growsLayer 9 1) r10_4612 :=
  row10_4612.next_ready mark9_1024 ready9_1024 (by decide +kernel)

theorem act_4612_0 : LineAction r10_4612 gen_4612_0 pairs_4612_0 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_0) hp localReady10_4612 viable10_4612
    auto_4612_0 valid_4612_0 mem_4612_0 stepsOk_4612_0

theorem act_4612_1 : LineAction r10_4612 gen_4612_1 pairs_4612_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_1) hp localReady10_4612 viable10_4612
    auto_4612_1 valid_4612_1 mem_4612_1 stepsOk_4612_1

theorem act_4612_2 : LineAction r10_4612 gen_4612_2 pairs_4612_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_2) hp localReady10_4612 viable10_4612
    auto_4612_2 valid_4612_2 mem_4612_2 stepsOk_4612_2

theorem act_4612_3 : LineAction r10_4612 gen_4612_3 pairs_4612_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_3) hp localReady10_4612 viable10_4612
    auto_4612_3 valid_4612_3 mem_4612_3 stepsOk_4612_3

theorem act_4612_4 : LineAction r10_4612 gen_4612_4 pairs_4612_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_4) hp localReady10_4612 viable10_4612
    auto_4612_4 valid_4612_4 mem_4612_4 stepsOk_4612_4

theorem act_4612_5 : LineAction r10_4612 gen_4612_5 pairs_4612_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_5) hp localReady10_4612 viable10_4612
    auto_4612_5 valid_4612_5 mem_4612_5 stepsOk_4612_5

theorem act_4612_6 : LineAction r10_4612 gen_4612_6 pairs_4612_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_5) hp localReady10_4612 viable10_4612
    auto_4612_6 valid_4612_6 mem_4612_5 stepsOk_4612_5

theorem act_4612_7 : LineAction r10_4612 gen_4612_7 pairs_4612_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_5) hp localReady10_4612 viable10_4612
    auto_4612_7 valid_4612_7 mem_4612_5 stepsOk_4612_5

theorem act_4612_8 : LineAction r10_4612 gen_4612_8 pairs_4612_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_5) hp localReady10_4612 viable10_4612
    auto_4612_8 valid_4612_8 mem_4612_5 stepsOk_4612_5

theorem act_4612_9 : LineAction r10_4612 gen_4612_9 pairs_4612_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_5) hp localReady10_4612 viable10_4612
    auto_4612_9 valid_4612_9 mem_4612_5 stepsOk_4612_5

theorem act_4612_10 : LineAction r10_4612 gen_4612_10 pairs_4612_6 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_6) hp localReady10_4612 viable10_4612
    auto_4612_10 valid_4612_10 mem_4612_6 stepsOk_4612_6

theorem act_4612_11 : LineAction r10_4612 gen_4612_11 pairs_4612_7 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4612.sound
  exact lineAction_selected (qs := start_4612_7) hp localReady10_4612 viable10_4612
    auto_4612_11 valid_4612_11 mem_4612_7 stepsOk_4612_7

noncomputable def actions10_4612 : LineTable := [pairs_4612_0, pairs_4612_1, pairs_4612_2, pairs_4612_3, pairs_4612_4, pairs_4612_5, pairs_4612_5, pairs_4612_5, pairs_4612_5, pairs_4612_5, pairs_4612_6, pairs_4612_7]


theorem moves10_4612 : LineActions r10_4612 gs10_4612 actions10_4612 :=
  List.Forall₂.cons act_4612_0 (
  List.Forall₂.cons act_4612_1 (
  List.Forall₂.cons act_4612_2 (
  List.Forall₂.cons act_4612_3 (
  List.Forall₂.cons act_4612_4 (
  List.Forall₂.cons act_4612_5 (
  List.Forall₂.cons act_4612_6 (
  List.Forall₂.cons act_4612_7 (
  List.Forall₂.cons act_4612_8 (
  List.Forall₂.cons act_4612_9 (
  List.Forall₂.cons act_4612_10 (
  List.Forall₂.cons act_4612_11 (
  List.Forall₂.nil))))))))))))

theorem sub10_4612 : ∀ a ∈ actions10_4612, a ∈ small10_4612 := by
  have hs : actions10_4612 ⊆ small10_4612 := by decide +kernel
  exact fun _ ha => hs ha

theorem good10_4612 : GoodActions r10_4612 small10_4612 := by
  intro a ha
  simp only [small10_4612, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,auto_4612_0,act_4612_0⟩
  · exact ⟨_,_,auto_4612_1,act_4612_1⟩
  · exact ⟨_,_,auto_4612_2,act_4612_2⟩
  · exact ⟨_,_,auto_4612_3,act_4612_3⟩
  · exact ⟨_,_,auto_4612_4,act_4612_4⟩
  · exact ⟨_,_,auto_4612_5,act_4612_5⟩
  · exact ⟨_,_,auto_4612_10,act_4612_10⟩
  · exact ⟨_,_,auto_4612_11,act_4612_11⟩

theorem fibres10_4612 : BasisBlock [4,2,1,1,1,1] 1 r10_4612 (singleBases reps10_4612) :=
  Index.block mark10_4612 localReady10_4612 (by decide +kernel) viable10_4612
    moves10_4612 sub10_4612 good10_4612 pass10_4612

theorem localReady10_4616 : Ready [4,2,1,1,1,1] (growsLayer 9 1) r10_4616 :=
  row10_4616.next_ready mark9_1024 ready9_1024 (by decide +kernel)

theorem act_4616_0 : LineAction r10_4616 gen_4616_0 pairs_4616_0 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_0) hp localReady10_4616 viable10_4616
    auto_4616_0 valid_4616_0 mem_4616_0 stepsOk_4616_0

theorem act_4616_1 : LineAction r10_4616 gen_4616_1 pairs_4616_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_1) hp localReady10_4616 viable10_4616
    auto_4616_1 valid_4616_1 mem_4616_1 stepsOk_4616_1

theorem act_4616_2 : LineAction r10_4616 gen_4616_2 pairs_4616_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_1) hp localReady10_4616 viable10_4616
    auto_4616_2 valid_4616_2 mem_4616_1 stepsOk_4616_1

theorem act_4616_3 : LineAction r10_4616 gen_4616_3 pairs_4616_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_1) hp localReady10_4616 viable10_4616
    auto_4616_3 valid_4616_3 mem_4616_1 stepsOk_4616_1

theorem act_4616_4 : LineAction r10_4616 gen_4616_4 pairs_4616_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_2) hp localReady10_4616 viable10_4616
    auto_4616_4 valid_4616_4 mem_4616_2 stepsOk_4616_2

theorem act_4616_5 : LineAction r10_4616 gen_4616_5 pairs_4616_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_3) hp localReady10_4616 viable10_4616
    auto_4616_5 valid_4616_5 mem_4616_3 stepsOk_4616_3

theorem act_4616_6 : LineAction r10_4616 gen_4616_6 pairs_4616_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_4) hp localReady10_4616 viable10_4616
    auto_4616_6 valid_4616_6 mem_4616_4 stepsOk_4616_4

theorem act_4616_7 : LineAction r10_4616 gen_4616_7 pairs_4616_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_5) hp localReady10_4616 viable10_4616
    auto_4616_7 valid_4616_7 mem_4616_5 stepsOk_4616_5

theorem act_4616_8 : LineAction r10_4616 gen_4616_8 pairs_4616_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_1) hp localReady10_4616 viable10_4616
    auto_4616_8 valid_4616_8 mem_4616_1 stepsOk_4616_1

theorem act_4616_9 : LineAction r10_4616 gen_4616_9 pairs_4616_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_1) hp localReady10_4616 viable10_4616
    auto_4616_9 valid_4616_9 mem_4616_1 stepsOk_4616_1

theorem act_4616_10 : LineAction r10_4616 gen_4616_10 pairs_4616_6 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_6) hp localReady10_4616 viable10_4616
    auto_4616_10 valid_4616_10 mem_4616_6 stepsOk_4616_6

theorem act_4616_11 : LineAction r10_4616 gen_4616_11 pairs_4616_7 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_4616.sound
  exact lineAction_selected (qs := start_4616_7) hp localReady10_4616 viable10_4616
    auto_4616_11 valid_4616_11 mem_4616_7 stepsOk_4616_7

noncomputable def actions10_4616 : LineTable := [pairs_4616_0, pairs_4616_1, pairs_4616_1, pairs_4616_1, pairs_4616_2, pairs_4616_3, pairs_4616_4, pairs_4616_5, pairs_4616_1, pairs_4616_1, pairs_4616_6, pairs_4616_7]


theorem moves10_4616 : LineActions r10_4616 gs10_4616 actions10_4616 :=
  List.Forall₂.cons act_4616_0 (
  List.Forall₂.cons act_4616_1 (
  List.Forall₂.cons act_4616_2 (
  List.Forall₂.cons act_4616_3 (
  List.Forall₂.cons act_4616_4 (
  List.Forall₂.cons act_4616_5 (
  List.Forall₂.cons act_4616_6 (
  List.Forall₂.cons act_4616_7 (
  List.Forall₂.cons act_4616_8 (
  List.Forall₂.cons act_4616_9 (
  List.Forall₂.cons act_4616_10 (
  List.Forall₂.cons act_4616_11 (
  List.Forall₂.nil))))))))))))

theorem sub10_4616 : ∀ a ∈ actions10_4616, a ∈ small10_4616 := by
  have hs : actions10_4616 ⊆ small10_4616 := by decide +kernel
  exact fun _ ha => hs ha

theorem good10_4616 : GoodActions r10_4616 small10_4616 := by
  intro a ha
  simp only [small10_4616, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,auto_4616_0,act_4616_0⟩
  · exact ⟨_,_,auto_4616_1,act_4616_1⟩
  · exact ⟨_,_,auto_4616_4,act_4616_4⟩
  · exact ⟨_,_,auto_4616_5,act_4616_5⟩
  · exact ⟨_,_,auto_4616_6,act_4616_6⟩
  · exact ⟨_,_,auto_4616_7,act_4616_7⟩
  · exact ⟨_,_,auto_4616_10,act_4616_10⟩
  · exact ⟨_,_,auto_4616_11,act_4616_11⟩

theorem fibres10_4616 : BasisBlock [4,2,1,1,1,1] 1 r10_4616 (singleBases reps10_4616) :=
  Index.block mark10_4616 localReady10_4616 (by decide +kernel) viable10_4616
    moves10_4616 sub10_4616 good10_4616 pass10_4616

theorem localReady10_15104 : Ready [4,2,1,1,1,1] (growsLayer 9 1) r10_15104 :=
  row10_15104.next_ready mark9_12032 ready9_12032 (by decide +kernel)

theorem act_15104_0 : LineAction r10_15104 gen_15104_0 pairs_15104_0 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_0) hp localReady10_15104 viable10_15104
    auto_15104_0 valid_15104_0 mem_15104_0 stepsOk_15104_0

theorem act_15104_1 : LineAction r10_15104 gen_15104_1 pairs_15104_1 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_1) hp localReady10_15104 viable10_15104
    auto_15104_1 valid_15104_1 mem_15104_1 stepsOk_15104_1

theorem act_15104_2 : LineAction r10_15104 gen_15104_2 pairs_15104_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_2) hp localReady10_15104 viable10_15104
    auto_15104_2 valid_15104_2 mem_15104_2 stepsOk_15104_2

theorem act_15104_3 : LineAction r10_15104 gen_15104_3 pairs_15104_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_3) hp localReady10_15104 viable10_15104
    auto_15104_3 valid_15104_3 mem_15104_3 stepsOk_15104_3

theorem act_15104_4 : LineAction r10_15104 gen_15104_4 pairs_15104_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_3) hp localReady10_15104 viable10_15104
    auto_15104_4 valid_15104_4 mem_15104_3 stepsOk_15104_3

theorem act_15104_5 : LineAction r10_15104 gen_15104_5 pairs_15104_2 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_2) hp localReady10_15104 viable10_15104
    auto_15104_5 valid_15104_5 mem_15104_2 stepsOk_15104_2

theorem act_15104_6 : LineAction r10_15104 gen_15104_6 pairs_15104_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_4) hp localReady10_15104 viable10_15104
    auto_15104_6 valid_15104_6 mem_15104_4 stepsOk_15104_4

theorem act_15104_7 : LineAction r10_15104 gen_15104_7 pairs_15104_3 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_3) hp localReady10_15104 viable10_15104
    auto_15104_7 valid_15104_7 mem_15104_3 stepsOk_15104_3

theorem act_15104_8 : LineAction r10_15104 gen_15104_8 pairs_15104_4 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_4) hp localReady10_15104 viable10_15104
    auto_15104_8 valid_15104_8 mem_15104_4 stepsOk_15104_4

theorem act_15104_9 : LineAction r10_15104 gen_15104_9 pairs_15104_5 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_5) hp localReady10_15104 viable10_15104
    auto_15104_9 valid_15104_9 mem_15104_5 stepsOk_15104_5

theorem act_15104_10 : LineAction r10_15104 gen_15104_10 pairs_15104_6 := by
  obtain ⟨H,_,_,xs,hp⟩ := mark10_15104.sound
  exact lineAction_selected (qs := start_15104_6) hp localReady10_15104 viable10_15104
    auto_15104_10 valid_15104_10 mem_15104_6 stepsOk_15104_6

noncomputable def actions10_15104 : LineTable := [pairs_15104_0, pairs_15104_1, pairs_15104_2, pairs_15104_3, pairs_15104_3, pairs_15104_2, pairs_15104_4, pairs_15104_3, pairs_15104_4, pairs_15104_5, pairs_15104_6]


theorem moves10_15104 : LineActions r10_15104 gs10_15104 actions10_15104 :=
  List.Forall₂.cons act_15104_0 (
  List.Forall₂.cons act_15104_1 (
  List.Forall₂.cons act_15104_2 (
  List.Forall₂.cons act_15104_3 (
  List.Forall₂.cons act_15104_4 (
  List.Forall₂.cons act_15104_5 (
  List.Forall₂.cons act_15104_6 (
  List.Forall₂.cons act_15104_7 (
  List.Forall₂.cons act_15104_8 (
  List.Forall₂.cons act_15104_9 (
  List.Forall₂.cons act_15104_10 (
  List.Forall₂.nil)))))))))))

theorem sub10_15104 : ∀ a ∈ actions10_15104, a ∈ small10_15104 := by
  have hs : actions10_15104 ⊆ small10_15104 := by decide +kernel
  exact fun _ ha => hs ha

theorem good10_15104 : GoodActions r10_15104 small10_15104 := by
  intro a ha
  simp only [small10_15104, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,auto_15104_0,act_15104_0⟩
  · exact ⟨_,_,auto_15104_1,act_15104_1⟩
  · exact ⟨_,_,auto_15104_2,act_15104_2⟩
  · exact ⟨_,_,auto_15104_3,act_15104_3⟩
  · exact ⟨_,_,auto_15104_6,act_15104_6⟩
  · exact ⟨_,_,auto_15104_9,act_15104_9⟩
  · exact ⟨_,_,auto_15104_10,act_15104_10⟩

theorem fibres10_15104 : BasisBlock [4,2,1,1,1,1] 1 r10_15104 (singleBases reps10_15104) :=
  Index.block mark10_15104 localReady10_15104 (by decide +kernel) viable10_15104
    moves10_15104 sub10_15104 good10_15104 pass10_15104

def live10 : List Code := [r10_0, r10_4608, r10_4612, r10_4616, r10_15104]
def last11 : List BasisLabel :=
  labels r10_0 (singleBases reps10_0) ++
  labels r10_4608 (singleBases reps10_4608) ++
  labels r10_4612 (singleBases reps10_4612) ++
  labels r10_4616 (singleBases reps10_4616) ++
  labels r10_15104 (singleBases reps10_15104) ++ []

theorem allLast : BasisBlocks [4,2,1,1,1,1] 1 live10 last11 :=
  .cons fibres10_0 (.cons fibres10_4608 (.cons fibres10_4612 (.cons fibres10_4616 (.cons fibres10_15104 (.nil)))))

theorem cardLast : last11.length = 178 := by decide +kernel

end Gruppen2048.Flat
