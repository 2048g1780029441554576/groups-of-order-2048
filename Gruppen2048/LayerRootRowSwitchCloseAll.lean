module

public import Gruppen2048.LayerRootRowSwitchValuations

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem close_all
    (h0 : ∀ i, E0.witness.Price E0.attached i)
    (h1 : ∀ i, E1.witness.Price E1.attached i)
    (h2 : ∀ i, E2.witness.Price E2.attached i)
    (h3 : ∀ i, E3.witness.Price E3.attached i)
    (h4 : ∀ i, E4.witness.Price E4.attached i)
    (h5 : ∀ i, E5.witness.Price E5.attached i)
    (h6 : ∀ i, E6.witness.Price E6.attached i)
    (h7 : ∀ i, E7.witness.Price E7.attached i)
    (h8 : ∀ i, E8.witness.Price E8.attached i)
    (h9 : ∀ i, E9.witness.Price E9.attached i)
    (h10 : ∀ i, E10.witness.Price E10.attached i)
    (h11 : ∀ i, E11.witness.Price E11.attached i)
    (h12 : ∀ i, E12.witness.Price E12.attached i)
    (h13 : ∀ i, E13.witness.Price E13.attached i)
    (h14 : ∀ i, E14.witness.Price E14.attached i) :
    profileCount [3,4,3,1] = 3405164 :=
  by_price ⟨h0,
    h1,
    h2,
    h3,
    h4,
    h5,
    h6,
    h7,
    (fun i _ => h8 i),
    h9,
    h10,
    h11,
    h12,
    h13,
    h14⟩

#print axioms close_all

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
