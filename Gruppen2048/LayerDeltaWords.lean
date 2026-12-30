module

public import Gruppen2048.LayerWordSpan

/-! Die Spalten des Basiswechsels verwenden nur P und U in Vorwärtsrichtung.
Der gemeinsame Rückzug ändert den aufgespannten Raum nicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Packed

open Third Third.Pairing Start Grid

variable {d k m : ℕ}

def pull (P : First d) (k : ℕ) := topLinear P.symm (MulEquiv.refl (V k))

theorem pull_onto (P : First d) : Function.Surjective (pull P k) :=
  (changeColumnsEquiv P.symm (lin (MulEquiv.refl (V k)))).surjective

def delta (P : First d) (U : V k ≃* V k) := (deltaTop P U).comp (pull P k)

theorem pull_diag (P : First d) (p : Space d k) (v : Vec d) :
    diag (pull P k p) v = diag p (P v) :=
  changeColumns_apply P.symm (lin (MulEquiv.refl (V k))) p v

theorem top_pull (P : First d) (U : V k ≃* V k) (p : Space d k) :
    topLinear P U (pull P k p) = fun a => lin U (p a) := by
  apply diag_injective
  funext v
  obtain ⟨x,rfl⟩ := P.surjective v
  rw [top_diag,pull_diag]
  simp [diag,bil,map_sum,map_smul]

def pullEntry (P : Fin d → Vec d) (p q : Pair d) :=
  let a := p.val.1
  let b := p.val.2
  let x := P q.val.1
  let y := P q.val.2
  if q.val.1 = q.val.2 then x a * x b else x a * y b + y a * x b

theorem pull_single (P : First d) (p : Slot d k) (q : Pair d) :
    pull P k (single p) q = pullEntry (fun i => P (unit i)) p.1 q • unit p.2 := by
  have hc := congrFun (columns_diag (pull P k (single p))) q
  rw [← hc]
  simp only [columns,pol,pull_diag,single_diag,map_add,Pi.add_apply,pullEntry]
  split
  · rfl
  · rw [← sub_smul,← sub_smul]
    congr 1
    ring

def deltaEntry (cols : Fin d → Vec d) (upper : Fin k → Vec k) (p q : Slot d k) : F :=
  (if q.1 = p.1 then upper p.2 q.2 else 0) -
    (if p.2 = q.2 then pullEntry cols p.1 q.1 else 0)

theorem delta_single (P : First d) (U : V k ≃* V k) (p q : Slot d k) :
    delta P U (single p) q.1 q.2 =
      deltaEntry (fun i => P (unit i)) (fun j => lin U (unit j)) p q := by
  simp only [delta,deltaTop,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    top_pull,Pi.sub_apply,pull_single,Pi.smul_apply,smul_eq_mul,deltaEntry]
  by_cases ha : q.1 = p.1 <;> by_cases hb : p.2 = q.2 <;> simp [single,ha,unit,hb]

theorem delta_cert (g : Grid d k m) (P : First d) (U : V k ≃* V k)
    {cols : Fin d → Vec d} {upper : Fin k → Vec k}
    (hP : ∀ i, P (unit i) = cols i) (hU : ∀ j, lin U (unit j) = upper j)
    (ws : List ℕ) (hl : ws.length = m)
    (hc : ∀ i : Fin ws.length, ∀ j : Fin m,
      deltaEntry cols upper (g.slot (i.cast hl)) (g.slot j) = unpack m (ws.get i) j) :
    g.Cert (LinearMap.range (deltaTop P U)) ws := by
  have he : LinearMap.range (delta P U) = LinearMap.range (deltaTop P U) := by
    rw [delta,LinearMap.range_comp,LinearMap.range_eq_top.mpr (pull_onto _),Submodule.map_top]
  rw [← he]
  have hh (i : Fin ws.length) :
      g.flat (delta P U (single (g.slot (i.cast hl)))) = unpack m (ws.get i) := by
    funext j
    change delta P U _ (g.slot j).1 (g.slot j).2 = _
    rw [delta_single,funext hP,funext hU]
    exact hc i j
  refine g.cert _ _ (fun i => ⟨_,LinearMap.mem_range_self _ _,hh i⟩) ?_
  rintro _ ⟨p,rfl⟩
  rw [single_sum p]
  simp only [map_sum,map_smul]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ ?_
  obtain ⟨i,hi⟩ := g.onto (a,b)
  have he' := hh (i.cast hl.symm)
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq,hi] at he'
  rw [he']
  exact entry _ _

#print axioms delta_cert

end Gruppen2048.Binary.Fourth.Layer.Packed
