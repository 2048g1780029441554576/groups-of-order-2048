module

public import Gruppen2048.Pc222Route6
public import Gruppen2048.PcLineOrbit
public import Gruppen2048.PcSixTest9_0
public import Gruppen2048.PcSixTest9_9
public import Gruppen2048.PcSixTest9_24
public import Gruppen2048.PcSixTest9_28
public import Gruppen2048.PcSixActions7_18
public import Gruppen2048.PcSixActions7_43

/-!
# Trennung der Eltern für das Profil [2,2,2,1,2,2]

Nur sechs Codes der Länge neun werden in der letzten Stufe benötigt.
Sie stammen von drei verschiedenen Eltern. Innerhalb der beiden Blöcke
mit Geschwistern genügen ihre Bahnen auf den eindimensionalen Faktoren.
-/

@[expose] public section

namespace Gruppen2048.PC.SixLast

open Eight222

private def supported (p : List ℕ) (r : Code) :=
  ∃ (H : Type) (_ : Group H), HasShape H p ∧ HasCode H r

private theorem absolute {p : List ℕ} {cs : List Code}
    (hd : cs.Pairwise (DistinctAt p)) (hs : ∀ r ∈ cs, supported p r) :
    cs.Pairwise Apart := by
  apply hd.imp_of_mem
  intro r s hr _ h G _ h₁ h₂
  obtain ⟨H,_,hh,hc⟩ := hs r hr
  obtain ⟨e⟩ := hc.equiv h₁
  obtain ⟨xs,hp⟩ := h₁
  let : Finite G := hp.finite
  exact h (hh.iso e) ⟨xs,hp⟩ h₂

theorem apart7 : [r7_2, r7_4, r7_18, r7_43].Pairwise Apart := by
  have hs : [r7_2, r7_4, r7_18, r7_43].Sublist active7 := by decide +kernel
  apply absolute (diff7.sublist hs)
  simp only [List.forall_mem_cons]
  exact ⟨mark7_2.sound, mark7_4.sound, mark7_18.sound, mark7_43.sound, by simp⟩

private theorem ok2 : Ready [2,2,2,1] growsFast r7_2 :=
  ready_lift branchInfo6_1 (b := 5160) (by decide +kernel)

private theorem ok18 : Ready [2,2,2,1] growsFast r7_18 :=
  ready_lift branchInfo6_4 (b := 5161) (by decide +kernel)

private theorem ok43 : Ready [2,2,2,1] growsFast r7_43 :=
  ready_lift branchInfo6_9 (b := 7204) (by decide +kernel)

private theorem child {r s : Code} {gs : Mark.Moves} {bs : List ℕ}
    (hm : Mark.Marked [2,2,2,1] r gs) (hr : Ready [2,2,2,1] growsFast r)
    (hw : LayerRow growsFast 2 r bs s) : supported [2,2,2,1,2] s := by
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  exact hw.sound hp hh (by decide) hr

private theorem block2 : LayerBlock [2,2,2,1] 2 r7_2 [r9_0] :=
  layerBlock_of_rows mark7_2.sound (by decide) ok2
    (.cons row9_0 .nil) (List.pairwise_singleton _ _)

/-- Zu den beiden Kindern des Elterncodes 18 gehören je zwei Maskenräume. -/
private def spaces18 : List (List Mark.Lines) :=
  [[[66668,34610208,34674764], [66669,34610209,34674764]],
   [[66668,34610209,34674765], [66669,34610208,34674765]]]

private theorem block18 : LayerBlock [2,2,2,1] 2 r7_18 [r9_36,r9_37] :=
  mark7_18.block ok18 (by decide) moves7_18 (tss := spaces18)
    (.cons row9_36 (.cons row9_37 .nil)) list7_18 (by decide +kernel)

/-- Die drei Bahnen über dem Elterncode 43 haben die Größen vier, vier und acht. -/
private def spaces43 : List (List Mark.Lines) :=
  [[[1118332,33622140,34609152], [1118333,33622141,34609152],
    [1118333,33622140,34609153], [1118332,33622141,34609153]],
   [[1118332,33630324,34617352], [1118333,33630325,34617352],
    [1118333,33630324,34617353], [1118332,33630325,34617353]],
   [[1126516,33622140,34617352], [1126516,33630324,34609152],
    [1126517,33622141,34617352], [1126517,33622140,34617353],
    [1126516,33622141,34617353], [1126517,33630325,34609152],
    [1126517,33630324,34609153], [1126516,33630325,34609153]]]

private theorem block43 : LayerBlock [2,2,2,1] 2 r7_43 [r9_96,r9_98,r9_112] :=
  mark7_43.block ok43 (by decide) moves7_43 (tss := spaces43)
    (.cons row9_96 (.cons row9_98 (.cons row9_112 .nil))) list7_43 (by decide +kernel)

theorem apart9 : [r9_0,r9_36,r9_37,r9_96,r9_98,r9_112].Pairwise Apart := by
  have h₄ : LayerBlock [2,2,2,1] 2 r7_4 [] := ⟨.nil, fun _ h => by contradiction⟩
  have hd := layer_join (.cons block2 (.cons h₄ (.cons block18 (.cons block43 .nil)))) apart7
  apply absolute (p := [2,2,2,1,2]) (cs := [r9_0,r9_36,r9_37,r9_96,r9_98,r9_112]) hd
  simp only [List.forall_mem_cons]
  exact ⟨child mark7_2 ok2 row9_0, child mark7_18 ok18 row9_36,
         child mark7_18 ok18 row9_37, child mark7_43 ok43 row9_96,
         child mark7_43 ok43 row9_98, child mark7_43 ok43 row9_112, by simp⟩

end Gruppen2048.PC.SixLast
