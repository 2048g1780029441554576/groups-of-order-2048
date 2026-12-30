module

public import Gruppen2048.PcFibre
public import Gruppen2048.PcResidual

/-!
# Gemeinsame Relationswerte im Faserprodukt

Die Hebungen derselben Erzeugerliste werden eintragsweise zu Elementen
des Faserprodukts verbunden. Der j-te Relationswert liegt im gemeinsamen
Kern. Seine i-te Koordinate wird vom j-ten Bit der i-ten Erweiterung
bestimmt. Das gilt auch für eine leere Familie von Erweiterungen.
-/

@[expose] public section

namespace Gruppen2048.PC.Fibre

variable {H : Type} [Group H] {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
  {π : ∀ i, G i →* H} {xs : List H} {ys : ∀ i, List (G i)} {rs : Code}
  {b : ι → ℕ} {z : ∀ i, G i}

/-- Eine Spalte der Relationsbits als Element des gemeinsamen Kerns. -/
def residual (π : ∀ i, G i →* H) (z : ∀ i, G i) (hz : ∀ i, π i (z i) = 1)
    (b : ι → ℕ) (j : ℕ) : (base π).ker :=
  (kerEquiv π).symm fun i => if (b i).testBit j then
    ⟨z i,MonoidHom.mem_ker.mpr (hz i)⟩ else 1

theorem kerEquiv_residual (π : ∀ i, G i →* H) (z : ∀ i, G i) (hz : ∀ i, π i (z i) = 1)
    (b : ι → ℕ) (j : ℕ) (i : ι) :
    kerEquiv π (residual π z hz b j) i =
      if (b i).testBit j then ⟨z i,MonoidHom.mem_ker.mpr (hz i)⟩ else 1 := by
  rw [residual, MulEquiv.apply_symm_apply]

@[simp] theorem coord_residual (π : ∀ i, G i →* H) (z : ∀ i, G i)
    (hz : ∀ i, π i (z i) = 1) (b : ι → ℕ) (j : ℕ) (i : ι) :
    coord π i (residual π z hz b j).val = if (b i).testBit j then z i else 1 := by
  change (kerEquiv π (residual π z hz b j) i).val = _
  rw [kerEquiv_residual, apply_ite Subtype.val]
  rfl

/-- Listen sind durch ihre Projektionen auf die Basis und alle Koordinaten
des Faserprodukts bestimmt. -/
theorem list_ext {as bs : List (bundle π)} (hb : as.map (base π) = bs.map (base π))
    (hc : ∀ i, as.map (coord π i) = bs.map (coord π i)) : as = bs := by
  apply List.ext_getElem
  · simpa only [List.length_map] using congrArg List.length hb
  · intro j hj _
    apply bundle_ext
    · have h := List.getElem_of_eq hb (i := j) (by simpa using hj)
      rw [List.getElem_map,List.getElem_map] at h
      exact h
    · intro i
      have h := List.getElem_of_eq (hc i) (i := j) (by simpa using hj)
      rw [List.getElem_map,List.getElem_map] at h
      exact h

/-- Zusammenfügen der Erzeugerlisten über derselben Basisliste. -/
theorem exists_list (hm : ∀ i, (ys i).map (π i) = xs) :
    ∃ ws : List (bundle π), ws.map (base π) = xs ∧ ∀ i, ws.map (coord π i) = ys i := by
  have hl (i : ι) : (ys i).length = xs.length := by
    simpa only [List.length_map] using congrArg List.length (hm i)
  let f (j : Fin xs.length) : bundle π :=
    ⟨(xs[j.val],fun i => (ys i)[j.val]'(by rw [hl]; exact j.isLt)),mem_bundle.mpr (by
      intro i
      have h := List.getElem_of_eq (hm i) (i := j.val) (by rw [hm]; exact j.isLt)
      rw [List.getElem_map] at h
      exact h)⟩
  refine ⟨List.ofFn f,?_,?_⟩
  · rw [List.map_ofFn]
    exact List.ofFn_get xs
  · intro i
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,hl]
    · intro j _ _
      rw [List.getElem_map,List.getElem_ofFn]
      rfl

theorem relValues_residual {ws : List (bundle π)}
    (hp : Presents rs xs) (hb : Bounded rs)
    (hq : ∀ i, Presents (liftCode rs (b i)) (ys i ++ [z i]))
    (hm : ws.map (base π) = xs) (hc : ∀ i, ws.map (coord π i) = ys i)
    (hz : ∀ i, π i (z i) = 1) :
    relValues rs ws = (List.range (liftSize rs)).map (fun j => (residual π z hz b j).val) := by
  apply list_ext
  · have hone := (relValues_iff (b := 0) hb hp.rels.length (one_pow 2)
      (Subgroup.one_mem (Subgroup.center H))).mp
      ((liftCode_ok rs 0).relations_append_one hb xs hp.rels)
    rw [relValues_map, hm, hone, List.map_map]
    unfold pads
    apply List.map_congr_left
    intro j _
    simp only [ite_self, Function.comp_apply]
    exact (MonoidHom.mem_ker.mp (residual π z hz b j).property).symm
  · intro i
    obtain ⟨ρ,_,_,hne,hcent,hker⟩ := hp.project (hq i) hb (liftCode_ok rs (b i))
    have hlen : (ys i).length = rs.length := by
      simpa only [List.length_append, List.length_singleton, liftCode_length, Nat.succ.injEq]
        using (hq i).rels.length
    have he := (relValues_iff hb hlen (Extension.square ρ (z i) hker hne) hcent).mp (hq i).rels
    rw [relValues_map, hc, he]
    simp only [pads, List.map_map, Function.comp_def, coord_residual]

theorem exists_residual (hp : Presents rs xs) (hb : Bounded rs)
    (hq : ∀ i, Presents (liftCode rs (b i)) (ys i ++ [z i]))
    (hm : ∀ i, (ys i).map (π i) = xs) (hz : ∀ i, π i (z i) = 1) :
    ∃ ws : List (bundle π), ws.map (base π) = xs ∧ (∀ i, ws.map (coord π i) = ys i) ∧
      relValues rs ws = (List.range (liftSize rs)).map (fun j => (residual π z hz b j).val) := by
  obtain ⟨ws,hw,hc⟩ := exists_list hm
  exact ⟨ws,hw,hc,relValues_residual hp hb hq hw hc hz⟩

end Gruppen2048.PC.Fibre
