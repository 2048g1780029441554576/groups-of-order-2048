module
public import Gruppen2048.ShortMarkMix

/-! Kriterium für die Vollständigkeit einer Primkette mit fester letzter Gerade. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {s : Bool}
abbrev BL (s : Bool) := List (AddAut (V s) × ℕ)
def bWord (l : BL s) : List ℕ → AddAut (V s)
  | [] => 1
  | i::w => (l.map Prod.fst).getD i 1 * bWord l w

theorem bWord_mem (l : BL s) (w : List ℕ) : bWord l w ∈ cl (l.map Prod.fst) := by
  induction w with
  | nil => exact one_mem _
  | cons i w ih =>
    rw [bWord]
    refine Subgroup.mul_mem _ ?_ ih
    rw [List.getD_eq_getElem?_getD]
    by_cases h : i < (l.map Prod.fst).length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact Subgroup.subset_closure (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by omega),Option.getD_none]
      exact one_mem _

def verifyB : BL s → List (List (List ℕ)) → Prop
  | [],_ => True
  | _::_,[] => False
  | (g,p)::l,ws::rest => verifyB l rest ∧ p.Prime ∧
    (∀ a, (g^p) a = bWord l (ws.getD 0 []) a) ∧
    ∀ j : Fin l.length, ∀ a, (g*l[j.val].1*g⁻¹) a = bWord l (ws.getD (j.val+1) []) a

theorem primB : ∀ (l : BL s) (w : List (List (List ℕ))), verifyB l w → Prim l
  | [],_,_ => trivial
  | _::_,[],h => False.elim h
  | (g,p)::l,ws::rest,h => by
    refine Full.prim_cons (primB l rest h.1) h.2.1 ?_ ?_
    · rw [AddEquiv.ext h.2.2.1]
      apply bWord_mem
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hk
      rw [List.getElem_map,AddEquiv.ext (h.2.2.2 ⟨j,by simpa using hj⟩)]
      apply bWord_mem

theorem allB (l : BL s) (hl : ∀ i : Fin l.length, l[i.val].1 (zV s) = zV s)
    (ws : List (List ℕ)) (hw : ∀ b : XY s, validXY b → b ∈ ws.map (fun w => pic (bWord l w))) :
    cl (l.map Prod.fst) = FixLine s := by
  have sub : cl (l.map Prod.fst) ≤ FixLine s := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show g ∈ l.map Prod.fst from hg)
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
    exact hl ⟨j,hj⟩
  refine le_antisymm sub ?_
  intro g hg
  obtain ⟨w,_,he⟩ := List.mem_map.mp (hw (pic g) (pic_valid g hg))
  have hm := bWord_mem l w
  have eq : bWord l w = g := by
    apply AddEquiv.ext
    intro a
    rw [← mix_pic (β := bWord l w) (sub hm),← mix_pic (β := g) hg,he]
  exact eq ▸ hm

#print axioms primB
#print axioms allB
end Gruppen2048.Fifth.ShortMark
