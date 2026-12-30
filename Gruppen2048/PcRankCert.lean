module

public import Gruppen2048.PcBasisKey
public import Gruppen2048.PcPlaneReach
public import Gruppen2048.PcTripleCover

/-!
# Bahnen von Maskenräumen

Jeder Vertreter erhält als Schlüssel die Summe der siebten Potenzen
seiner Masken. Entscheidend für die Trennung sind die geprüften strikten
Ungleichungen zwischen den Schlüsseln ausgewählter Vertreter.
-/

@[expose] public section

namespace Gruppen2048.PC

open Mark

variable {p : List ℕ} {k : ℕ} {t : Code → ℕ → Bool} {rs : Code} {gs : Moves}
    {as small : LineTable} {vs bs : List ℕ} {z : BasisTree}
    {os : List (List ℕ × List Lines)} {paths : List PlaneRoute}
    {bases : List (List ℕ)}

theorem triple_good {vs bs : List ℕ} (hm : bs ∈ tripleBases vs) : GoodBasis 3 vs bs := by
  obtain ⟨a,ha,b,hb,c,hc,_,_,hab,_,_,_,_,hac,hbc,habc,rfl⟩ := mem_tripleBases.mp hm
  refine ⟨rfl,?_⟩
  rw [Nat.xor_assoc] at habc
  simp [combos, ha, hb, hc, hab, hac, hbc, habc]

theorem BasisCover.empty (h : BasisCover k vs bases) (hv : viable rs t = vs)
    (hr : Ready p t rs) (hpos : 0 < p.length) (he : bases = []) :
    BasisBlock p k rs [] := by
  subst bases
  refine ⟨?_,by simp,?_,.nil⟩
  · intro G _ _ hg hc
    exact h.candidates hv (by simp) hg hpos hr hc
  · intro G K _ _ _ _ b hb
    contradiction

theorem rankOrbit_mem (h : os.all (orbitBound k vs small) = true)
    (hr : os.map Prod.fst = z.rows) (hb : bs ∈ z.rows) :
    ∃ ts, orbitBound k vs small (bs,ts) = true := by
  rw [← hr] at hb
  obtain ⟨⟨b,ts⟩,ht,rfl⟩ := List.mem_map.mp hb
  exact ⟨ts,List.all_eq_true.mp h _ ht⟩

theorem Mark.Marked.rankBlock (hm : Marked p rs gs) (hr : Ready p t rs)
    (hpos : 0 < p.length) (hv : viable rs t = vs) (ha : LineActions rs gs as)
    (hsub : ∀ a ∈ as, a ∈ small) (hg : GoodActions rs small)
    (hbase : BasisCover k vs bases) (hgood : ∀ b ∈ bases, GoodBasis k vs b)
    (ho : os.all (orbitBound k vs small) = true)
    (hz : os.map Prod.fst = z.rows) (hk : rankCheck z.rows = true)
    (he : paths.map Prod.fst = bases) (hc : routesCheck z small paths = true) :
    BasisBlock p k rs z.rows := by
  subst vs
  have hw : ∀ b ∈ z.rows, GoodBasis k (viable rs t) b := by
    intro b hb
    obtain ⟨ts,ht⟩ := rankOrbit_mem ho hz hb
    exact orbitBound_good ht
  obtain ⟨H,_,hh,xs,hp⟩ := hm.sound
  refine ⟨?_,fun b hb => (hw b hb).sound hp hh hr,?_,?_⟩
  · intro G _ _ hG hparent
    obtain ⟨b,hb,hb'⟩ := hbase.candidates rfl hgood hG hpos hr hparent
    rw [← he] at hb
    exact routesCheck_sound hm.bound hg hc hb hb'
  · intro G K _ _ _ _ b hb hG hK h₁ h₂
    exact (hw b hb).unique hp hh hpos hr hG hK h₁ h₂
  · apply List.pairwise_map.mpr
    apply (rankCheck_pairwise hk).imp_of_mem
    intro b d hb hd hlt
    obtain ⟨ts,ht⟩ := rankOrbit_mem ho hz hb
    exact hm.basisApart hr hpos ha (hw _ hb) (hw _ hd)
      (trapped_of_subset hsub (orbitBound_trapped ht)) (orbitBound_avoids ht (hw _ hd) hlt)

end Gruppen2048.PC
