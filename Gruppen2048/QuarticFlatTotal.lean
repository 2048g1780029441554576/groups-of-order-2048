module

public import Gruppen2048.QuarticFlatSum
public import Gruppen2048.QuarticFlatCells1
public import Gruppen2048.QuarticFlatCellsLast
public import Gruppen2048.QuarticFlatCells2
public import Gruppen2048.QuarticFlatCells3
public import Gruppen2048.QuarticFlatCells4
public import Gruppen2048.QuarticFlatCells5
public import Gruppen2048.QuarticFlatCells6
public import Gruppen2048.QuarticFlatCells7

/-! Sum of the single-radical incidence expression in dimension six. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

theorem step {i n v s : ℕ} (h : block i n = v) (hs : tailMass (i+n) = s) :
    tailMass i = v+s := (part h).trans (congrArg (v + ·) hs)

set_option maxRecDepth 8192 in
theorem words6 :
    ((matrices6.zip weights6).map (fun p => p.2 * mass 6 21 places6 p.1)).sum =
      248484 * 20158709760 := by
  rw [← evaluate_jobs]
  change tailMass 0 = _
  have h228 := step block228 done
  have h222 := step block222 h228
  have h216 := step block216 h222
  have h210 := step block210 h216
  have h204 := step block204 h210
  have h198 := step block198 h204
  have h192 := step block192 h198
  have h186 := step block186 h192
  have h180 := step block180 h186
  have h174 := step block174 h180
  have h168 := step block168 h174
  have h162 := step block162 h168
  have h156 := step block156 h162
  have h150 := step block150 h156
  have h144 := step block144 h150
  have h138 := step block138 h144
  have h132 := step block132 h138
  have h126 := step block126 h132
  have h120 := step block120 h126
  have h115 := step block115 h120
  have h109 := step block109 h115
  have h103 := step block103 h109
  have h97 := step block97 h103
  have h91 := step block91 h97
  have h85 := step block85 h91
  have h79 := step block79 h85
  have h73 := step block73 h79
  have h67 := step block67 h73
  have h61 := step block61 h67
  have h58 := step block58 h61
  have h55 := step block55 h58
  have h52 := step block52 h55
  have h49 := step block49 h52
  have h46 := step block46 h49
  have h43 := step block43 h46
  have h40 := step block40 h43
  have h37 := step block37 h40
  have h34 := step block34 h37
  have h31 := step block31 h34
  have h28 := step block28 h31
  have h25 := step block25 h28
  have h22 := step block22 h25
  have h19 := step block19 h22
  have h16 := step block16 h19
  have h13 := step block13 h16
  have h10 := step block10 h13
  have h7 := step block7 h10
  have h4 := step block4 h7
  have h0 := step block0 h4
  exact h0

end Gruppen2048.Binary.Fourth.Flat.Incidence
