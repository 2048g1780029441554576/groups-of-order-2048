module
public import Gruppen2048.FlatSGroup

@[expose] public section
namespace Gruppen2048.Flat.S

variable {i : I}

def phi (a : Fin 32) : K i := elt (a.val+16*(a.val/16))
def little (a : Fin 4) : K i := elt (2*(a.val%2)+8*(a.val/2))
def inner (a : Fin 16) : K i := elt (a.val%8+32*(a.val/8))
def norm (i : I) (x : Fin 4) (y : Fin 32) : Fin 16 × U :=
  let t := if i.val = 0 then 0x5e387ae2ed9b967e78fbe0e993868bb3adcbb936d4abf32cc9bd3ec49f3b7eeefdabd6bf7bffecf9a3c64ab0a9c7a906946af028c5ad0e8456285aa26c99927668dba068918283a38d8b3834d0a3e30c893c3cc0972b5eae7ca9d2b76bdfac78a1c242a0898728049062e008852c0c80 else if i.val = 1 then 0xf76a5ea878b9d2d72adfaa7cb1c2e3e28d8d3c24d0c3a20c8f382cc03e797ae4e98b961e39fbe6ed83862af1a9c1ad16940ab128c3a91e84ff7a7ee8f9bbd6df3affeafdb3c6ebf2adcdbd26d4cbb22ccfb92ec436695aa46889921629dba66c818222e189812c149002a10883281c80 else if i.val = 2 then 0x1eb978e6e58bb63ef9f9e4e183a68bb3adcbb936d4abf32cc9bd3ec4dfba7ceaf5bbf6fffafde8f1b3e64ab0a9c7a906946af028c5ad0e8416a958a66489b236e9d9a46081a283a38d8b3834d0a3e30c893c3cc0d7aa5caa74b9f2f7eadda870b1e242a0898728049062e008852c0c80 else 0x97abddae74a1e2b7eb5cac70a9f2e3e28d8d3c24d0c3a20c8f382cc05eb8f9e2e593a67ef878e0e19bb62af1a9c1ad16940ab128c3a91e849fbbfdeef5a3e6bffb7cecf1abf6ebf2adcdbd26d4cbb22ccfb92ec456a8d9a26491a276e858a06099b222e189812c149002a10883281c80
  let n := t >>> (7*(x.val*32+y.val))
  (⟨n/8%16,by omega⟩,⟨n%8,by omega⟩)

set_option maxHeartbeats 8000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem norm_ok : ∀ i x y, let h := norm i x y
    ; let a : K i := inner h.1
    ; (little x * w = a * act h.2 w * a⁻¹) ∧ (phi y * z = a * act h.2 z * a⁻¹) := by
  decide +kernel

theorem norm_inner : ∀ i k, (inner k : K i) = phi ⟨k.val%8+16*(k.val/8),by omega⟩ := by
  decide +kernel

theorem no_duplicate : ∀ i, ∀ h : Fin 32, ∀ a b,
    phi h * act a w = act b w * (phi h : K i) →
    phi h * act a z = act b z * (phi h : K i) → a = b := by decide +kernel

end Gruppen2048.Flat.S
