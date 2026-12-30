module

public import Gruppen2048.Pc222Route8

/-!
# Die sechs Elterngruppen für [2,2,2,1,1,1,2]

Fünf der Markierungen wurden schon für die längeren Profile verwendet.
Für den sechsten Elternteil ergänzen wir das Bahnzertifikat. Die gemeinsame
Trennung folgt aus den vier verschiedenen Vorgängern und den beiden
bereits auf der nächsten Stufe trennbaren Geschwisterpaaren.
-/

@[expose] public section

namespace Gruppen2048.PC

namespace Eight222

open Mark

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def gs9_8 : Moves := [[1, 14, 4, 376, 400, 224, 320, 384, 256], [69, 6, 260, 40, 144, 32, 64, 128, 256], [65, 98, 260, 200, 272, 32, 64, 128, 256], [57, 42, 36, 472, 272, 288, 448, 128, 256], [113, 34, 68, 72, 272, 160, 320, 128, 256], [33, 2, 196, 8, 16, 416, 320, 128, 256], [65, 18, 260, 8, 16, 288, 64, 128, 256], [65, 66, 260, 136, 16, 32, 64, 128, 256], [129, 2, 260, 8, 16, 32, 64, 128, 256], [1, 130, 4, 264, 16, 32, 64, 128, 256], [1, 2, 4, 8, 16, 32, 64, 128, 256], [257, 2, 4, 8, 16, 32, 64, 128, 256], [1, 258, 4, 8, 16, 32, 64, 128, 256], [257, 258, 4, 8, 16, 32, 64, 128, 256]]

def orbit9_8 : Orbit := ⟨[⟨[1, 14, 4, 376, 400, 224, 320, 384],[1, 238, 4, 56, 144, 224, 320, 384, 256]⟩,
  ⟨[69, 6, 260, 40, 144, 32, 64, 128],[325, 262, 260, 40, 144, 32, 64, 128, 256]⟩,
  ⟨[65, 98, 260, 200, 272, 32, 64, 128],[65, 98, 260, 200, 272, 32, 64, 128, 256]⟩,
  ⟨[57, 42, 36, 472, 272, 288, 448, 128],[249, 490, 292, 344, 272, 288, 448, 128, 256]⟩,
  ⟨[113, 34, 68, 72, 272, 160, 320, 128],[241, 162, 324, 328, 272, 160, 320, 128, 256]⟩,
  ⟨[33, 2, 196, 8, 16, 416, 320, 128],[417, 2, 452, 8, 16, 416, 320, 128, 256]⟩,
  ⟨[65, 18, 260, 8, 16, 288, 64, 128],[65, 18, 260, 8, 16, 288, 64, 128, 256]⟩,
  ⟨[65, 66, 260, 136, 16, 32, 64, 128],[65, 66, 260, 136, 16, 32, 64, 128, 256]⟩,
  ⟨[129, 2, 260, 8, 16, 32, 64, 128],[129, 2, 260, 8, 16, 32, 64, 128, 256]⟩,
  ⟨[1, 130, 4, 264, 16, 32, 64, 128],[1, 130, 4, 264, 16, 32, 64, 128, 256]⟩],
  [(⟨16924888,[1, 2, 4, 8, 16, 32, 64, 128],[1, 2, 4, 8, 16, 32, 64, 128, 256]⟩, [(0, [0]), (0, [1]), (0, [2]), (0, [3]), (0, [4]), (0, [5]), (0, [6]), (0, [7]), (0, []), (0, [8]), (0, [9]), (0, [8, 9])])]⟩

theorem cert9_8 : orbit9_8.quick r8_3 gs8_3 16924888 = true := by decide +kernel

theorem checked9_8 : orbit9_8.check r8_3 gs8_3 16924888 = true :=
  branchInfo8_3.checked (b := 16924888) (by decide +kernel) cert9_8

theorem mark9_8 : Marked [2,2,2,1,1,1] r9_8 gs9_8 :=
  branchInfo8_3.child (b := 16924888) (by decide +kernel) checked9_8

end Eight222

namespace SevenLast

open Eight222

theorem parent_8 : Mark.Marked [2,2,2,1,1,1] r9_8 gs9_8 := mark9_8

theorem parent_12 : Mark.Marked [2,2,2,1,1,1] r9_12 gs9_12 := mark9_12

theorem parent_85 : Mark.Marked [2,2,2,1,1,1] r9_85 gs9_85 := mark9_85

theorem parent_184 : Mark.Marked [2,2,2,1,1,1] r9_184 gs9_184 := mark9_184

theorem parent_219 : Mark.Marked [2,2,2,1,1,1] r9_219 gs9_219 := mark9_219

theorem parent_223 : Mark.Marked [2,2,2,1,1,1] r9_223 gs9_223 := mark9_223

private theorem siblings : [r9_8, r9_12].Pairwise Apart :=
  branchInfo8_3.block (active := [16924888,16924889]) (
    .cons (o := orbit9_8) (by decide +kernel) checked9_8 (by decide +kernel)
      (.single (by decide +kernel)))

private theorem chosen_routes :
    Routes [2,2,2,1,1] [r8_3,r8_45,r8_97,r8_111]
      [r9_8,r9_12,r9_85,r9_184,r9_219,r9_223] := by
  have h : [r9_219,r9_223].Pairwise Apart := block8_111.sublist (by decide +kernel)
  exact .cons (branchInfo8_3.reports [16924888,16924889]) siblings (
    .cons (branchInfo8_45.reports [13131972]) (List.pairwise_singleton _ _) (
    .cons (branchInfo8_97.reports [17481956]) (List.pairwise_singleton _ _) (
    .cons (branchInfo8_111.reports [17449164,17449165]) h .nil)))

theorem distinct_parents :
    [r9_8,r9_12,r9_85,r9_184,r9_219,r9_223].Pairwise (DistinctAt [2,2,2,1,1,1]) :=
  chosen_routes.distinct (diff8.sublist (by decide +kernel))

private theorem marked_parent {r : Code} (hr : r ∈ [r9_8,r9_12,r9_85,r9_184,r9_219,r9_223]) :
    ∃ gs : Mark.Moves, Mark.Marked [2,2,2,1,1,1] r gs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,parent_8⟩
  · exact ⟨_,parent_12⟩
  · exact ⟨_,parent_85⟩
  · exact ⟨_,parent_184⟩
  · exact ⟨_,parent_219⟩
  · exact ⟨_,parent_223⟩

theorem apart_parents : [r9_8,r9_12,r9_85,r9_184,r9_219,r9_223].Pairwise Apart := by
  apply List.Pairwise.imp_of_mem _ distinct_parents
  intro r s hr _ hd G inst hx hy
  obtain ⟨_,hm⟩ := marked_parent hr
  obtain ⟨H,_,hh,hq⟩ := hm.sound
  obtain ⟨e⟩ := hq.equiv hx
  have : Finite G := (Classical.choose_spec hx).finite
  exact hd (hh.iso e) hx hy

end SevenLast
end Gruppen2048.PC
