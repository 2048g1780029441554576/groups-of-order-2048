module

public import Gruppen2048.PcRankCert
public import Gruppen2048.PcPairAction

/-!
# Eindimensionale Abschlussstufe

Jeder zulässige Vektor liefert eine Basis aus genau einem Eintrag. Damit
greift der gleiche Bahnbeweis wie bei mehrdimensionalen letzten Schichten.
-/

@[expose] public section

namespace Gruppen2048.PC

def singleBases (vs : List ℕ) := vs.map (fun v => [v])

theorem singleBases_cover (vs : List ℕ) : BasisCover 1 vs (singleBases vs) := by
  intro b _ hv
  have hm : b 0 ∈ maskLines b := by
    apply basis_mem_tail_combos
    exact List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩
  exact ⟨[b 0],List.mem_map.mpr ⟨_,hv _ hm,rfl⟩,fun y hy => (List.mem_singleton.mp hy).symm ▸ hm⟩

theorem single_good {vs bs : List ℕ} (hm : bs ∈ singleBases vs) : GoodBasis 1 vs bs := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact ⟨rfl,by simp [combos,ha]⟩

theorem plane_good {vs bs : List ℕ} (hm : bs ∈ planeBases vs) : GoodBasis 2 vs bs := by
  obtain ⟨a,ha,c,hc,_,_,hac,rfl⟩ := mem_planeBases.mp hm
  exact ⟨rfl,by simp [combos,ha,hc,hac]⟩

end Gruppen2048.PC
