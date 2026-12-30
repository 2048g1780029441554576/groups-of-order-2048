module

public import Gruppen2048.LayerFubini

/-! Eliminieren einer Gruppe rein linearer Variablen aus einem
ansonsten beliebigen Gleichungssystem. Für eine Variable aus s bleibt
der zusätzliche Faktor im Zähler, für eine Variable aus t kürzt er sich
gegen den Nenner. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Interval

variable {T Y S : Type} [AddCommGroup T] [Module F T] [Module.Finite F T]
    [AddCommGroup Y] [Module F Y] (D : T →ₗ[F] Y) (g : S → Y)

theorem strip_linear :
    Nat.card {z : T × S // D z.1 = g z.2} =
      2^Module.finrank F (LinearMap.ker D) * Nat.card {s // g s ∈ LinearMap.range D} := by
  let I := {s // g s ∈ LinearMap.range D}
  choose a ha using fun s : I => (show ∃ a, D a = g s.val from s.property)
  let e : (LinearMap.ker D × I) ≃ {z : T × S // D z.1 = g z.2} :=
    { toFun := fun p => ⟨(p.1.val + a p.2,p.2.val),by
        change D (p.1.val + a p.2) = g p.2.val
        rw [map_add,LinearMap.mem_ker.mp p.1.property,zero_add,ha]⟩
      invFun := fun z =>
        let s : I := ⟨z.val.2,z.val.1,z.property⟩
        (⟨z.val.1-a s,LinearMap.mem_ker.mpr (by rw [map_sub,ha,z.property]; exact sub_self _)⟩,s)
      left_inv := fun p => Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) rfl
      right_inv := fun z => Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl) }
  rw [← Nat.card_congr e,Nat.card_prod,card_eq_two_pow_finrank]

variable [Module.Finite F Y]

theorem strip_s (r : ℕ) :
    2^Module.finrank F Y * Nat.card {z : T × S // D z.1 = g z.2} / 2^r =
      2^(Module.finrank F (Y ⧸ LinearMap.range D) + Module.finrank F T) *
        Nat.card {s // g s ∈ LinearMap.range D} / 2^r := by
  rw [strip_linear,← mul_assoc,← pow_add,
    ← Submodule.finrank_quotient_add_finrank (LinearMap.range D),add_assoc,
    LinearMap.finrank_range_add_finrank_ker]

theorem strip_t (r : ℕ) :
    2^Module.finrank F Y * Nat.card {z : T × S // D z.1 = g z.2} /
      2^(r + Module.finrank F T) =
      2^Module.finrank F (Y ⧸ LinearMap.range D) *
        Nat.card {s // g s ∈ LinearMap.range D} / 2^r := by
  rw [strip_s,pow_add,pow_add,mul_right_comm (2^Module.finrank F (Y ⧸ LinearMap.range D)),
    Nat.mul_div_mul_right _ _ (by positivity)]

#print axioms strip_s
#print axioms strip_t

end Gruppen2048.Binary.Fourth.Layer
