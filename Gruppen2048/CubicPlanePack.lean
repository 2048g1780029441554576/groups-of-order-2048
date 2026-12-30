module

public import Gruppen2048.CubicPlaneWaySound
public import Gruppen2048.CubicRouteMass

/-! Kurze Zertifikate für die Bahnen der ersten Linearform.
Die Ziffern eines Wortes wählen eine geprüfte Zeile und eine Folge von
Basiswechseln. Die Entpackung ist für die Korrektheit unerheblich, da der
Kernel jede erreichte Zeile und die vollständige Summe kontrolliert. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

open Pairing Pairing.Route

def unpackWalk (base : ℕ) : ℕ → ℕ → Route.Path
  | 0, _ => []
  | n+1, z =>
    if z = 0 then []
    else (z-1)%base :: unpackWalk base n ((z-1)/base)

def unpackSteps (d depth width data : ℕ) (moves : List Move) (tab : List Seed) : List Step :=
  (List.range (2^d)).map fun l =>
    let z := (data >>> (l*width)) % 2^width
    (l,tab[z % tab.length]!,unpackWalk moves.length depth (z / tab.length))

def checkSeeds (d m : ℕ) (ps : Places) (gs : List ℕ) (tab : List Seed) : Bool :=
  tab.all fun a => decide (a.1 < 2^d) && fastRow d m ps gs a.1 == a.2

theorem checkSeeds_ok {d m : ℕ} {ps : Places} {gs : List ℕ} {tab : List Seed}
    (h : checkSeeds d m ps gs tab = true) : tabOK d m ps gs tab := by
  intro a ha
  have hh := List.all_eq_true.mp h a ha
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using hh

def checkPack (d m : ℕ) (ps : Places) (xs gs : List ℕ) (moves : List Move)
    (tab : List Seed) (depth width data n : ℕ) : Bool :=
  let rs := unpackSteps d depth width data moves tab
  dualCheck d xs gs && moves.all (goodMove d xs) && checkSeeds d m ps gs tab &&
    rs.all (goodStep moves tab) && tally rs == n

theorem checkPack_ok {d m : ℕ} {ps : Places} {xs gs : List ℕ} {moves : List Move}
    {tab : List Seed} {depth width data n : ℕ} (hp : GoodPlaces d m ps)
    (hx : GoodMatrix d xs) (hc : checkPack d m ps xs gs moves tab depth width data n = true) :
    Intrinsic.higherSum 2 (decode d xs) = n / 6 := by
  simp only [checkPack,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hg,hm⟩,ht⟩,hr⟩,hn⟩ := hc
  have he : (unpackSteps d depth width data moves tab).map Prod.fst = List.range (2^d) := by
    simp [unpackSteps,List.map_map,Function.comp_def]
  have hw := certify_rows hp hx hg hm (checkSeeds_ok ht) hr he hn
  rw [sparse_eq hp (dualCheck_ok (decode_encodes hx) hg)] at hw
  omega

end Gruppen2048.Binary.Third.Plane
