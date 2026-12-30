module

public import Gruppen2048.LayerProjection
public import Gruppen2048.LayerSplit
public import Gruppen2048.LayerBatch

/-! Schnittstelle zwischen der Rahmenwirkung und dem numerischen
Rangtest. Die Nachweise betreffen die Zuordnung der Klassen, lineare
Abbildungen und Gleichungen, keine vorausgesetzte Fixpunktzahl. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

namespace Eval

theorem encoded_sum {S : Type} [Fintype S] {c : Code} (h : valid c = true)
    (R : S → Vec c.r →ₗ[F] Vec c.m) (L : S → Vec c.m)
    (e : Vec c.cols.length ≃ S × Vec c.r)
    (he : ∀ x, Holds c x ↔ R (e x).1 (e x).2 = L (e x).1) :
    value c = ∑ s, solutions c.m (R s) (L s) := by
  let f : {x // Holds c x} ≃ {p : S × Vec c.r // R p.1 p.2 = L p.1} :=
    Equiv.subtypeEquiv e he
  have hh := fubini R L
  rw [Module.finrank_fin_fun,Module.finrank_fin_fun] at hh
  rw [value_eq h,Nat.card_congr f,← hh,Nat.mul_div_cancel_left _ (by positivity)]

end Eval

namespace Start

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r) (P : Sym r)

structure Encoding (c : Eval.Code) where
  n : ℕ
  U : V k ≃* V k
  ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U
  v : Vec n → Lower r
  b : Vec n → Pair d → Vec k
  π : (Pair d → Vec k) →ₗ[F] Vec c.m
  R : Vec n → Vec c.r →ₗ[F] Vec c.m
  order : Vec c.cols.length ≃ Vec n × Vec c.r
  separated : Function.Injective (fun i => o.indexOf (v i))
  complete : ∀ z : Points r, P • z = z → ∃ i, z ∈ o.cell (v i)
  shift : ∀ i, P • o.classOf (v i,0) = o.classOf (v i,b i)
  onto : Function.Surjective π
  kernel : LinearMap.ker π = J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop P.val U)
  image : ∀ i, LinearMap.range (R i) = (o.periods (v i)).map π
  equations : ∀ x, Eval.Holds c x ↔ R (order x).1 (order x).2 = π (b (order x).1)

theorem encoded_fixed {c : Eval.Code} (h : Eval.valid c = true) (w : o.Encoding P c) :
    Nat.card (MulAction.fixedBy (Points r) P) = Eval.value c := by
  rw [o.fixed_projected P w.ht w.v w.b w.π w.R w.separated w.complete w.shift
    w.onto w.kernel w.image,Module.finrank_fin_fun]
  exact (Eval.encoded_sum h w.R (fun i => w.π (w.b i)) w.order w.equations).symm

#print axioms encoded_fixed

end Start
end Gruppen2048.Binary.Fourth.Layer
