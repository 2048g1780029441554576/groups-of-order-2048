module

public import Gruppen2048.PcInvariantGridEval

/-!
# Korrektheit der Koordinaten

Die geprüften Einzelschritte implizieren das Additionsgesetz für alle
Koordinaten. Dieses Argument setzt die Struktur des Endstücks nicht voraus.
-/

@[expose] public section

namespace Gruppen2048.PC.Grid

variable {G : Type} [Group G] {rs : Code} {xs : List G} {g : Grid}

private theorem valid_spec (hv : g.valid rs = true) :
    (0 < g.m ∧ 0 < g.n) ∧
      (∀ h < 2 ^ rs.length, g.pack (g.coord h).1 (g.coord h).2 = h) ∧
      (∀ a < g.m, ∀ b < g.n, g.step rs a b = true) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hv
  exact ⟨hv.1.1, hv.1.2, hv.2⟩

theorem pack_coord (hv : g.valid rs = true) (h : ℕ) (hl : h < 2 ^ rs.length) :
    g.pack (g.coord h).1 (g.coord h).2 = h := (valid_spec hv).2.1 h hl

theorem pack_step (hv : g.valid rs = true) (a b : ℕ) :
    ((g.pack a b < 2 ^ rs.length ∧
      (g.pack a b = 0 ↔ a % g.m = 0 ∧ b % g.n = 0)) ∧
      Quick.fast rs (g.pack 1 0) (g.pack a b) = g.pack (a+1) b) ∧
      Quick.fast rs (g.pack 0 1) (g.pack a b) = g.pack a (b+1) := by
  obtain ⟨⟨hm, hn⟩, _, hs⟩ := valid_spec hv
  have he := hs _ (Nat.mod_lt a hm) _ (Nat.mod_lt b hn)
  have he' : ((g.pack (a % g.m) (b % g.n) < 2 ^ rs.length ∧
      (g.pack (a % g.m) (b % g.n) = 0 ↔ a % g.m = 0 ∧ b % g.n = 0)) ∧
      Quick.fast rs (g.pack 1 0) (g.pack (a % g.m) (b % g.n)) =
        g.pack (a % g.m + 1) (b % g.n)) ∧
      Quick.fast rs (g.pack 0 1) (g.pack (a % g.m) (b % g.n)) =
        g.pack (a % g.m) (b % g.n + 1) := by
    simp only [step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    exact ⟨⟨⟨he.1.1.1, by simpa only [beq_iff_eq, Bool.and_eq_true]
      using Bool.eq_iff_iff.mp he.1.1.2⟩, he.1.2⟩, he.2⟩
  simpa only [pack, Nat.mod_mod, Nat.mod_add_mod] using he'

theorem pack_lt (hv : g.valid rs = true) (a b : ℕ) :
    g.pack a b < 2 ^ rs.length := (pack_step hv a b).1.1.1

def pt (g : Grid) (xs : List G) (v : Point) : G := word xs (g.pack v.1 v.2)

theorem eq_zero_iff (hv : g.valid rs = true) (a b : ℕ) :
    g.pack a b = 0 ↔ a % g.m = 0 ∧ b % g.n = 0 :=
  (pack_step hv a b).1.1.2

private theorem pt_next (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (hv : g.valid rs = true) (a b : ℕ) :
    g.pt xs (a+1,b) = g.pt xs (1,0) * g.pt xs (a,b) ∧
    g.pt xs (a,b+1) = g.pt xs (0,1) * g.pt xs (a,b) := by
  obtain ⟨⟨_, hx⟩, hy⟩ := pack_step hv a b
  rw [Quick.fast_eq hr hu hb _ _ (pack_lt hv 1 0) (pack_lt hv a b)] at hx
  rw [Quick.fast_eq hr hu hb _ _ (pack_lt hv 0 1) (pack_lt hv a b)] at hy
  simp only [pt, ← hx, ← hy, hr.word_mul, and_self]

theorem pt_add (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs)
    (hv : g.valid rs = true) (v w : Point) :
    g.pt xs (v + w) = g.pt xs v * g.pt xs w := by
  obtain ⟨a,b⟩ := v
  obtain ⟨c,d⟩ := w
  have hs := pt_next hr hu hb hv
  change g.pt xs (a+c,b+d) = g.pt xs (a,b) * g.pt xs (c,d)
  induction a with
  | zero =>
    induction b with
    | zero =>
      have he : g.pack 0 0 = 0 := (eq_zero_iff hv _ _).mpr (by simp)
      simp [pt, he, word_zero]
    | succ b ih =>
      rw [Nat.succ_add, (hs (0+c) (b+d)).2, (hs 0 b).2, ih, mul_assoc]
  | succ a ih =>
    rw [Nat.succ_add, (hs (a+c) (b+d)).1, (hs a b).1, ih, mul_assoc]

end Gruppen2048.PC.Grid
