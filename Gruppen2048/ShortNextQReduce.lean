module

public import Gruppen2048.Pc42Base
public import Gruppen2048.ShortNextJoin

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextQ
open Mark FourTwo TwoTwoThree
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

/-- Der Schnitt mit der Maske bildet die sieben nichtleeren Summen
einer zulässigen Dreierbasis wieder in die geprüfte Menge ab. -/
theorem noTriple {vs cols : List ℕ} (m : ℕ)
    (hin : vs.all (fun v => cols.contains (v &&& m)) = true)
    (hout : (cols.all fun a => cols.all fun b => cols.all fun c =>
      !(cols.contains (a ^^^ b) && cols.contains (a ^^^ c) &&
        cols.contains (b ^^^ c) && cols.contains (a ^^^ b ^^^ c))) = true) :
    tripleBases vs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro bs hb
  obtain ⟨a,ha,b,hb,c,hc,_,_,hab,_,_,_,_,hac,hbc,habc,_⟩ := mem_tripleBases.mp hb
  have h : ∀ v ∈ vs, v &&& m ∈ cols := by
    intro v hv
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hin v hv)
  have he := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hout _ (h a ha)) _ (h b hb)) _ (h c hc)
  have h1 := h _ hab
  have h2 := h _ hac
  have h3 := h _ hbc
  have h4 := h _ habc
  simp only [Plane.growth_xor_and] at h1 h2 h3 h4
  simp [List.contains_iff_mem,h1,h2,h3,h4] at he

theorem empty6_7 : Piece [4,2] 3 r6_7 [] :=
  emptyPiece (tripleBases_cover _) viable6_7 ready6_7 (by decide)
    (noTriple (cols := [262144, 1048576, 1310720]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_8 : Piece [4,2] 3 r6_8 [] :=
  emptyPiece (tripleBases_cover _) viable6_8 ready6_8 (by decide)
    (noTriple (cols := [262144, 1048608, 1310752]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9 : Piece [4,2] 3 r6_9 [] :=
  emptyPiece (tripleBases_cover _) viable6_9 ready6_9 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_15 : Piece [4,2] 3 r6_15 [] :=
  emptyPiece (tripleBases_cover _) viable6_15 ready6_15 (by decide)
    (noTriple (cols := [262144, 1065984, 1328128]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_19 : Piece [4,2] 3 r6_19 [] :=
  emptyPiece (tripleBases_cover _) viable6_19 ready6_19 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_87 : Piece [4,2] 3 r6_87 [] :=
  emptyPiece (tripleBases_cover _) viable6_87 ready6_87 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_91 : Piece [4,2] 3 r6_91 [] :=
  emptyPiece (tripleBases_cover _) viable6_91 ready6_91 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_95 : Piece [4,2] 3 r6_95 [] :=
  emptyPiece (tripleBases_cover _) viable6_95 ready6_95 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_97 : Piece [4,2] 3 r6_97 [] :=
  emptyPiece (tripleBases_cover _) viable6_97 ready6_97 (by decide)
    (noTriple (cols := [262144]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_519 : Piece [4,2] 3 r6_519 [] :=
  emptyPiece (tripleBases_cover _) viable6_519 ready6_519 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_527 : Piece [4,2] 3 r6_527 [] :=
  emptyPiece (tripleBases_cover _) viable6_527 ready6_527 (by decide)
    (noTriple (cols := [262672, 1066016, 1328688]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_529 : Piece [4,2] 3 r6_529 [] :=
  emptyPiece (tripleBases_cover _) viable6_529 ready6_529 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_576 : Piece [4,2] 3 r6_576 [] :=
  emptyPiece (tripleBases_cover _) viable6_576 ready6_576 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_577 : Piece [4,2] 3 r6_577 [] :=
  emptyPiece (tripleBases_cover _) viable6_577 ready6_577 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_591 : Piece [4,2] 3 r6_591 [] :=
  emptyPiece (tripleBases_cover _) viable6_591 ready6_591 (by decide)
    (noTriple (cols := [262672, 1049632, 1312304]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_592 : Piece [4,2] 3 r6_592 [] :=
  emptyPiece (tripleBases_cover _) viable6_592 ready6_592 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_593 : Piece [4,2] 3 r6_593 [] :=
  emptyPiece (tripleBases_cover _) viable6_593 ready6_593 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_600 : Piece [4,2] 3 r6_600 [] :=
  emptyPiece (tripleBases_cover _) viable6_600 ready6_600 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_601 : Piece [4,2] 3 r6_601 [] :=
  emptyPiece (tripleBases_cover _) viable6_601 ready6_601 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_609 : Piece [4,2] 3 r6_609 [] :=
  emptyPiece (tripleBases_cover _) viable6_609 ready6_609 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_611 : Piece [4,2] 3 r6_611 [] :=
  emptyPiece (tripleBases_cover _) viable6_611 ready6_611 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_637 : Piece [4,2] 3 r6_637 [] :=
  emptyPiece (tripleBases_cover _) viable6_637 ready6_637 (by decide)
    (noTriple (cols := [262672, 1196032, 1458704]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_638 : Piece [4,2] 3 r6_638 [] :=
  emptyPiece (tripleBases_cover _) viable6_638 ready6_638 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_646 : Piece [4,2] 3 r6_646 [] :=
  emptyPiece (tripleBases_cover _) viable6_646 ready6_646 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_957 : Piece [4,2] 3 r6_957 [] :=
  emptyPiece (tripleBases_cover _) viable6_957 ready6_957 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_958 : Piece [4,2] 3 r6_958 [] :=
  emptyPiece (tripleBases_cover _) viable6_958 ready6_958 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_966 : Piece [4,2] 3 r6_966 [] :=
  emptyPiece (tripleBases_cover _) viable6_966 ready6_966 (by decide)
    (noTriple (cols := [262672]) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9091 : Piece [4,2] 3 r6_9091 [] :=
  emptyPiece (tripleBases_cover _) viable6_9091 ready6_9091 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9137 : Piece [4,2] 3 r6_9137 [] :=
  emptyPiece (tripleBases_cover _) viable6_9137 ready6_9137 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9139 : Piece [4,2] 3 r6_9139 [] :=
  emptyPiece (tripleBases_cover _) viable6_9139 ready6_9139 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9155 : Piece [4,2] 3 r6_9155 [] :=
  emptyPiece (tripleBases_cover _) viable6_9155 ready6_9155 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9196 : Piece [4,2] 3 r6_9196 [] :=
  emptyPiece (tripleBases_cover _) viable6_9196 ready6_9196 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9515 : Piece [4,2] 3 r6_9515 [] :=
  emptyPiece (tripleBases_cover _) viable6_9515 ready6_9515 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9516 : Piece [4,2] 3 r6_9516 [] :=
  emptyPiece (tripleBases_cover _) viable6_9516 ready6_9516 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9582 : Piece [4,2] 3 r6_9582 [] :=
  emptyPiece (tripleBases_cover _) viable6_9582 ready6_9582 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9587 : Piece [4,2] 3 r6_9587 [] :=
  emptyPiece (tripleBases_cover _) viable6_9587 ready6_9587 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9596 : Piece [4,2] 3 r6_9596 [] :=
  emptyPiece (tripleBases_cover _) viable6_9596 ready6_9596 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9635 : Piece [4,2] 3 r6_9635 [] :=
  emptyPiece (tripleBases_cover _) viable6_9635 ready6_9635 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9651 : Piece [4,2] 3 r6_9651 [] :=
  emptyPiece (tripleBases_cover _) viable6_9651 ready6_9651 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9660 : Piece [4,2] 3 r6_9660 [] :=
  emptyPiece (tripleBases_cover _) viable6_9660 ready6_9660 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9732 : Piece [4,2] 3 r6_9732 [] :=
  emptyPiece (tripleBases_cover _) viable6_9732 ready6_9732 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9843 : Piece [4,2] 3 r6_9843 [] :=
  emptyPiece (tripleBases_cover _) viable6_9843 ready6_9843 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9845 : Piece [4,2] 3 r6_9845 [] :=
  emptyPiece (tripleBases_cover _) viable6_9845 ready6_9845 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9846 : Piece [4,2] 3 r6_9846 [] :=
  emptyPiece (tripleBases_cover _) viable6_9846 ready6_9846 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9868 : Piece [4,2] 3 r6_9868 [] :=
  emptyPiece (tripleBases_cover _) viable6_9868 ready6_9868 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9872 : Piece [4,2] 3 r6_9872 [] :=
  emptyPiece (tripleBases_cover _) viable6_9872 ready6_9872 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_9989 : Piece [4,2] 3 r6_9989 [] :=
  emptyPiece (tripleBases_cover _) viable6_9989 ready6_9989 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_19383 : Piece [4,2] 3 r6_19383 [] :=
  emptyPiece (tripleBases_cover _) viable6_19383 ready6_19383 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_19384 : Piece [4,2] 3 r6_19384 [] :=
  emptyPiece (tripleBases_cover _) viable6_19384 ready6_19384 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_19448 : Piece [4,2] 3 r6_19448 [] :=
  emptyPiece (tripleBases_cover _) viable6_19448 ready6_19448 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_19449 : Piece [4,2] 3 r6_19449 [] :=
  emptyPiece (tripleBases_cover _) viable6_19449 ready6_19449 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem empty6_81296 : Piece [4,2] 3 r6_81296 [] :=
  emptyPiece (tripleBases_cover _) viable6_81296 ready6_81296 (by decide)
    (noTriple (cols := []) 2057776 (by decide +kernel) (by decide +kernel))

theorem twoParents {ks0 ks511 : List Code}
    (h0 : Piece [4,2] 3 r6_0 ks0) (h511 : Piece [4,2] 3 r6_511 ks511) :
    Stage [4,2,3] (growsLayer 6 3) (ks0 ++ ks511) ∧ (ks0 ++ ks511).Pairwise Apart := by
  have h : PieceRun [4,2] 3 final6 (ks0 ++ ks511) := by
    have hh := (PieceRun.endNext (PieceRun.endNext (PieceRun.append (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext h0) (PieceRun.endNext (PieceRun.singleNext empty6_7) (PieceRun.singleNext empty6_8))) (PieceRun.endNext (PieceRun.singleNext empty6_9) (PieceRun.endNext (PieceRun.singleNext empty6_15) (PieceRun.singleNext empty6_19)))) (PieceRun.append (PieceRun.endNext (PieceRun.singleNext empty6_87) (PieceRun.endNext (PieceRun.singleNext empty6_91) (PieceRun.singleNext empty6_95))) (PieceRun.endNext (PieceRun.append (PieceRun.singleNext empty6_97) (PieceRun.singleNext h511)) (PieceRun.endNext (PieceRun.singleNext empty6_519) (PieceRun.singleNext empty6_527))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_529) (PieceRun.endNext (PieceRun.singleNext empty6_576) (PieceRun.singleNext empty6_577))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_591) (PieceRun.singleNext empty6_592)) (PieceRun.endNext (PieceRun.singleNext empty6_593) (PieceRun.singleNext empty6_600)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_601) (PieceRun.endNext (PieceRun.singleNext empty6_609) (PieceRun.singleNext empty6_611))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_637) (PieceRun.singleNext empty6_638)) (PieceRun.endNext (PieceRun.singleNext empty6_646) (PieceRun.singleNext empty6_957)))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_958) (PieceRun.endNext (PieceRun.singleNext empty6_966) (PieceRun.singleNext empty6_9091))) (PieceRun.endNext (PieceRun.singleNext empty6_9137) (PieceRun.endNext (PieceRun.singleNext empty6_9139) (PieceRun.singleNext empty6_9155)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_9196) (PieceRun.endNext (PieceRun.singleNext empty6_9515) (PieceRun.singleNext empty6_9516))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_9582) (PieceRun.singleNext empty6_9587)) (PieceRun.endNext (PieceRun.singleNext empty6_9596) (PieceRun.singleNext empty6_9635))))) (PieceRun.endNext (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_9651) (PieceRun.endNext (PieceRun.singleNext empty6_9660) (PieceRun.singleNext empty6_9732))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_9843) (PieceRun.singleNext empty6_9845)) (PieceRun.endNext (PieceRun.singleNext empty6_9846) (PieceRun.singleNext empty6_9868)))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_9872) (PieceRun.endNext (PieceRun.singleNext empty6_9989) (PieceRun.singleNext empty6_19383))) (PieceRun.endNext (PieceRun.endNext (PieceRun.singleNext empty6_19384) (PieceRun.singleNext empty6_19448)) (PieceRun.endNext (PieceRun.singleNext empty6_19449) (PieceRun.singleNext empty6_81296)))))))
    exact hh
  exact h.total stage6 apart6

#print axioms twoParents
end Gruppen2048.PC.ShortNextQ
