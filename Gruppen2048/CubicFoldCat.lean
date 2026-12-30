module

public import Gruppen2048.CubicWordRank

/-! Zwei linear kodierte Werte werden durch Aneinanderhängen ihrer
Koordinaten gemeinsam kodiert. Die gepackte Darstellung legt den ersten
Wert in die unteren n Bits und den zweiten in die Bits darüber.
Injektivität und Rang bleiben dabei erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {n m : ℕ}

/-- Die ersten n Koordinaten kodieren den ersten, die übrigen den zweiten Wert. -/
def catMap (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m) : (V × W) →ₗ[F] Vec (n+m) where
  toFun p := fun i =>
    if h : i.val < n then e p.1 ⟨i.val, h⟩
    else f p.2 ⟨i.val - n, by have := i.isLt; omega⟩
  map_add' p q := by
    funext i
    by_cases h : i.val < n <;> simp [h]
  map_smul' c p := by
    funext i
    by_cases h : i.val < n <;> simp [h]

theorem catMap_apply (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m) (p : V × W)
    (i : Fin (n+m)) :
    catMap e f p i =
      if h : i.val < n then e p.1 ⟨i.val, h⟩
      else f p.2 ⟨i.val - n, by have := i.isLt; omega⟩ := rfl

/-- Untere Koordinaten der gemeinsamen Kodierung. -/
theorem catMap_low (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m) (p : V × W)
    (i : Fin (n+m)) (h : i.val < n) :
    catMap e f p i = e p.1 ⟨i.val, h⟩ := by
  rw [catMap_apply]
  split
  · rfl
  · rename_i hn
    exact absurd h hn

/-- Obere Koordinaten der gemeinsamen Kodierung. -/
theorem catMap_high (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m) (p : V × W)
    (j : Fin m) :
    catMap e f p ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ = f p.2 j := by
  have hn : ¬ n + j.val < n := by omega
  rw [catMap_apply]
  split
  · rename_i h
    exact absurd h hn
  · exact congrArg (f p.2) (Fin.ext (by
      change n + j.val - n = j.val
      omega))

/-- Zwei injektive Kodierungen ergeben zusammen eine injektive Kodierung. -/
theorem catMap_injective (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m)
    (he : Function.Injective e) (hf : Function.Injective f) :
    Function.Injective (catMap e f) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h1 : a = c := by
    apply he
    funext i
    have hi : i.val < n + m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)
    have hc := congrFun h ⟨i.val, hi⟩
    exact (catMap_low e f (a, b) ⟨i.val, hi⟩ i.isLt).symm.trans
      (hc.trans (catMap_low e f (c, d) ⟨i.val, hi⟩ i.isLt))
  have h2 : b = d := by
    apply hf
    funext j
    have hc := congrFun h ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
    exact (catMap_high e f (a, b) j).symm.trans
      (hc.trans (catMap_high e f (c, d) j))
  rw [h1, h2]

/-- Gepacktes Aneinanderhängen: x belegt die unteren n Bits, y die Bits darüber. -/
def catBits (n x y : ℕ) : ℕ := (x % 2^n) ^^^ (y <<< n)

/-- Unterhalb von n sind genau die Bits von x sichtbar. -/
theorem catBits_low (x y : ℕ) {i : ℕ} (h : i < n) :
    (catBits n x y).testBit i = x.testBit i := by
  have hn : ¬ i ≥ n := by omega
  rw [catBits, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    decide_eq_true h, decide_eq_false hn, Bool.true_and, Bool.false_and,
    Bool.xor_false]

/-- Ab der Stelle n sind genau die Bits von y sichtbar. -/
theorem catBits_high (n x y j : ℕ) :
    (catBits n x y).testBit (n + j) = y.testBit j := by
  have hn : ¬ n + j < n := by omega
  have hg : n + j ≥ n := by omega
  rw [catBits, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    decide_eq_false hn, decide_eq_true hg, Bool.false_and, Bool.true_and,
    Bool.false_xor, Nat.add_sub_cancel_left]

/-- Das gepackte Aneinanderhängen stellt die gemeinsame Kodierung dar. -/
theorem unpack_cat (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m)
    {x y : ℕ} {a : V} {b : W} (ha : unpack n x = e a) (hb : unpack m y = f b) :
    unpack (n+m) (catBits n x y) = catMap e f (a,b) := by
  funext i
  by_cases h : i.val < n
  · rw [catMap_low e f (a, b) i h]
    refine Eq.trans ?_ (congrFun ha ⟨i.val, h⟩)
    change (if (catBits n x y).testBit i.val then (1 : F) else 0) =
      if x.testBit i.val then (1 : F) else 0
    rw [catBits_low x y h]
  · obtain ⟨j, hj⟩ : ∃ j : Fin m,
        i = ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ :=
      ⟨⟨i.val - n, by have := i.isLt; omega⟩, Fin.ext (by
        change i.val = n + (i.val - n)
        omega)⟩
    subst hj
    rw [catMap_high e f (a, b) j]
    refine Eq.trans ?_ (congrFun hb j)
    change (if (catBits n x y).testBit (n + j.val) then (1 : F) else 0) =
      if y.testBit j.val then (1 : F) else 0
    rw [catBits_high n x y j.val]

/-- Eine injektive lineare Kodierung erhält die Dimension jedes Unterraums. -/
theorem finrank_map_of_injective (e : V →ₗ[F] Vec n) (he : Function.Injective e)
    (S : Submodule F V) :
    Module.finrank F (S.map e) = Module.finrank F S := by
  have hinj : Function.Injective (e.comp S.subtype) :=
    he.comp Subtype.val_injective
  have hh : S.map e = LinearMap.range (e.comp S.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hh, LinearMap.finrank_range_of_inj hinj]

/-- Spannen die gepackten Spalten das Bild von S auf, so ist ihr Rang
die Dimension von S. -/
theorem boundedRank_of_span (e : V →ₗ[F] Vec n) (he : Function.Injective e)
    (S : Submodule F V) (xs : List ℕ)
    (h : Submodule.span F (values n xs) = S.map e) :
    boundedRank n xs = Module.finrank F S := by
  rw [boundedRank_eq, h]
  exact finrank_map_of_injective e he S

/-- Rangformel für Unterräume von Paaren in der gemeinsamen Kodierung. -/
theorem boundedRank_cat (e : V →ₗ[F] Vec n) (f : W →ₗ[F] Vec m)
    (he : Function.Injective e) (hf : Function.Injective f)
    (S : Submodule F (V × W)) (xs : List ℕ)
    (h : Submodule.span F (values (n+m) xs) = S.map (catMap e f)) :
    boundedRank (n+m) xs = Module.finrank F S :=
  boundedRank_of_span (catMap e f) (catMap_injective e f he hf) S xs h

end Gruppen2048.Binary.Third.Pairing.Fold
