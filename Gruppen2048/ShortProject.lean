module

public import Gruppen2048.Pc332111Chart

/-! Die Grundanteile der symbolischen Relationen sind die Relationen des
Elterncodes. Aus einem geprüften Hebungszeugnis bleibt deshalb nur noch
die Prüfung der Urbilder übrig. -/

@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem zip_base {xs ys : List Sym} (hl : xs.length = ys.length)
    (h : ∀ p ∈ xs.zip ys, p.1.base = p.2.base) :
    xs.map Sym.base = ys.map Sym.base := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.zip_cons_cons, List.forall_mem_cons] at h
      rw [List.map_cons, List.map_cons, ih hl h.2, show x.base = y.base from h.1]

theorem projected_checks {rs ss : Code} {xs : List Sym} (hb : Bounded rs)
    (hs : Bounded ss) {u v : ℕ} (hl : xs.length = ss.length)
    (hx : ∀ x ∈ xs, x.base < 2 ^ rs.length)
    (hc : ∀ p ∈ schecks (smul rs u) ss v xs, p.1.base = p.2.base) :
    checks (mul rs) ss (xs.map Sym.base) = true := by
  induction ss generalizing v xs with
  | nil => cases xs <;> simp_all [checks]
  | cons r ss ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [List.forall_mem_cons] at hx
      rw [schecks] at hc
      dsimp only at hc
      rw [List.forall_mem_cons,List.forall_mem_append] at hc
      have hz := zip_base (by simp only [List.length_map, simages_length, hl, hs.2.1]) hc.2.1
      have hh := hc.1
      rw [smul_base hb u x x hx.1 hx.1, seval_base hb u xs _ hx.2] at hh
      rw [List.map_map,List.map_map] at hz
      rw [List.map_cons,checks,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
      refine ⟨⟨ih hs.1 hl hx.2 hc.2.2,hh⟩,?_⟩
      rw [List.map_map]
      calc
        _ = xs.map (Sym.base ∘ smul rs u x) :=
          List.map_congr_left fun y hy => (smul_base hb u x y hx.1 (hx.2 y hy)).symm
        _ = _ := hz
        _ = (simages r.images (v+1)).map
            ((fun z => mul rs (eval (mul rs) (xs.map Sym.base) z) x.base) ∘ Sym.base) := by
          apply List.map_congr_left
          intro y _
          simp only [Function.comp_apply,smul_base hb u _ x (seval_lt hb u xs y hx.2) hx.1,
            seval_base hb u xs y hx.2]
        _ = _ := by rw [← List.map_map,simages_base]

def preCheck (rs : Code) (g pre : Images) : Bool :=
  pre.map (eval (Quick.fast rs) g) == ident rs.length

theorem packed_quick {rs : Code} {g pre ws : Images} {qs : List LinePair}
    (hr : Realizes rs) (hb : Bounded rs)
    (hm : packedCheck rs g ws qs = true) (hc : preCheck rs g pre = true) :
    quickMap rs rs g pre = true := by
  obtain ⟨H,_,xs,hp⟩ := hr
  simp only [packedCheck, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at hm
  obtain ⟨⟨⟨hl,ha⟩,_⟩,ht⟩ := hm
  have hh := projected_checks hb hb (v := rs.length + liftSize rs) (u := rs.length)
    ((simages_length g 0).trans hl) (Tests.simages_bdd ha 0)
    (fun p h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht p h)).1)
  rw [simages_base] at hh
  rw [quickMap, Bool.and_eq_true, Bool.and_eq_true, checks_fast hp hb rs g ha]
  exact ⟨⟨List.all_eq_true.mpr (fun x hx => decide_eq_true (ha x hx)),hh⟩,hc⟩

end Gruppen2048.PC.Mark.Slope
