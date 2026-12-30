module

public import Gruppen2048.CubicSmallCharts

/-! The shared mask computation gives the sum of the individual systems
over all assignments to all charts. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small.Packed

variable {n k r : ℕ}

theorem mix_eq (ms : List (ℕ → ℕ)) (ys : List ℕ) (hr : r ≤ n)
    (hb : ∀ f ∈ ms, ∀ y ∈ ys, ∀ i < k, f i * y < 2^r) :
    mix (ms.map (pack n k)) ys = pack n k (fun i => mix (ms.map (fun f => f i)) ys) ∧
    ∀ i < k, mix (ms.map (fun f => f i)) ys < 2^r := by
  induction ms generalizing ys with
  | nil => simp [mix, pack]
  | cons f ms ih =>
    cases ys with
    | nil => simp [mix, pack]
    | cons y ys =>
      obtain ⟨he, ht⟩ := ih ys (fun g hg z hz => hb _ (List.mem_cons_of_mem _ hg) _
        (List.mem_cons_of_mem _ hz))
      have hc := hb f List.mem_cons_self y List.mem_cons_self
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans_lt (guard_lt n)
      simp only [List.map_cons, mix]
      rw [he, pack_mul, pack_xor (fun i hi => (hc i hi).trans hh)
        (fun i hi => (ht i hi).trans hh)]
      exact ⟨rfl, fun i hi => Nat.xor_lt_two_pow (hc i hi) (ht i hi)⟩

def rowAt (m t : ℕ) (L : List Chart) (i : ℕ) (ys : List ℕ) :=
  mix ((patterns m t L).map (fun f => f i)) ys

theorem batch_eq {m t h : ℕ} (L : List Chart) (hc : Good h L) (cols : List (List ℕ))
    (hr : m*h ≤ n) (hl : cols.length ≤ n)
    (hb : ∀ ys ∈ cols, ∀ y ∈ ys, y < 2^m) (hs : size L * 2^cols.length < base n - 1) :
    batch n (size L) (m*h) (charts n m t L) cols =
      ∑ i ∈ Finset.range (size L), Wide.linearValue (m*h) (cols.map (rowAt m t L i)) := by
  let xs := cols.map (fun ys i => rowAt m t L i ys)
  have he (ys : List ℕ) (hy : ys ∈ cols) :=
    mix_eq (patterns m t L) ys hr (k := size L)
      (fun f hf y hy' => patterns_lt (hb ys hy y hy') L hc f hf)
  have hw : cols.map (mix (charts n m t L)) = xs.map (pack n (size L)) := by
    rw [charts_eq n m t h L hc, show xs = cols.map (fun ys i => rowAt m t L i ys) from rfl,
      List.map_map]
    exact List.map_congr_left fun ys hy => (he ys hy).1
  have ha : ∀ f ∈ xs, ∀ i < size L, f i < 2^(m*h) := by
    intro f hf
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hf
    exact (he ys hy).2
  have hx : xs.length = cols.length := List.length_map _
  rw [batch, hw, batched_eq xs hr (by omega) ha (by rw [hx]; exact hs)]
  simp only [xs, List.map_map, Function.comp_def]

#print axioms batch_eq

end Gruppen2048.Binary.Third.Small.Packed
