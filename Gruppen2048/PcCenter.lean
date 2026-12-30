module

public import Gruppen2048.PcInvariant

/-! Liegen die letzten Erzeuger im Zentrum, so entscheidet nur der Anfang
des Normalworts über die Zugehörigkeit zum Zentrum. -/

@[expose] public section

namespace Gruppen2048.PC

theorem countRange_periodic (f : ℕ → Bool) (k n : ℕ)
    (h : ∀ i < 2 ^ (k+n), f i = f (i % 2^k)) :
    countRange f (k+n) 0 = 2^n * countRange f k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, pow_succ] at h
    have eq : countRange f (k+n) (2^(k+n)) = countRange f (k+n) 0 := by
      rw [countRange_sum, countRange_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hd : 2^k ∣ 2^(k+n) := pow_dvd_pow _ (by omega)
      rw [zero_add, h _ (show 2^(k+n)+i < 2^(k+n)*2 by omega),
        Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod, ← h i (by omega)]
    rw [← Nat.add_assoc, countRange, Nat.zero_add, eq, ih (fun i hi => h i (by omega)),
      pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, two_mul]

variable {G : Type} [Group G] {rs : Code} {xs : List G}

private theorem short_word (k : ℕ) (xs : List G)
    (h : ∀ i, ∀ hi : i < xs.length, k ≤ i → xs[i] = 1) (a : ℕ) :
    word xs a = word (xs.take k) a := by
  induction xs generalizing k a with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      have hx : x = 1 := h 0 (by simp) le_rfl
      have ht := ih 0 (fun i hi _ => h (i+1) (by simpa) (Nat.zero_le _)) (a >>> 1)
      simp [word, ht, hx]
    | succ k =>
      have ht := ih k (fun i hi hk => h (i+1) (by simpa) (Nat.succ_le_succ hk)) (a >>> 1)
      rw [List.take_succ_cons, word, ht, word]

def centralTail (rs : Code) (k : ℕ) : Bool :=
  (List.range rs.length).all (fun i => decide (i < k) || Quick.central rs (2^i))

theorem center_short (hp : Presents rs xs) (hb : Bounded rs)
    {k : ℕ} (hk : k ≤ rs.length) (ht : centralTail rs k = true) :
    (Probe.central 0).count rs = 2 ^ (rs.length-k) * countRange (Quick.central rs) k 0 := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hc : ∀ i, ∀ hi : i < (xs.map π).length, k ≤ i → (xs.map π)[i] = 1 := by
    intro i hi hi'
    have hh : i < xs.length := by simpa using hi
    have hh' : i < rs.length := hp.rels.length ▸ hh
    simp only [centralTail, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at ht
    have hh1 := (Quick.central_iff hp hb _ (Nat.pow_lt_pow_right (by decide : 1 < 2) hh')).mp
      ((ht i hh').resolve_left (Nat.not_lt.mpr hi'))
    rw [word_single xs i hh] at hh1
    rw [List.getElem_map, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hh1
  have hv (a : ℕ) : π (word xs (a % 2^k)) = π (word xs a) := by
    have hl : ((xs.map π).take k).length = k := by
      rw [List.length_take, List.length_map, hp.rels.length, min_eq_left hk]
    rw [← word_map, ← word_map, short_word k _ hc, short_word k _ hc a]
    simpa only [hl] using word_mod ((xs.map π).take k) a
  change countRange (Quick.central rs) rs.length 0 = _
  have hn : k + (rs.length-k) = rs.length := Nat.add_sub_of_le hk
  suffices countRange (Quick.central rs) (k+(rs.length-k)) 0 = _ by rwa [hn] at this
  apply countRange_periodic
  rw [hn]
  intro i hi
  have hr : i % 2^k < 2^rs.length := lt_of_le_of_lt (Nat.mod_le _ _) hi
  apply Bool.eq_iff_iff.mpr
  rw [Quick.central_iff hp hb i hi, Quick.central_iff hp hb _ hr]
  have hkπ : π.ker = Subgroup.center G := QuotientGroup.ker_mk' _
  rw [← hkπ, MonoidHom.mem_ker, MonoidHom.mem_ker, hv]

end Gruppen2048.PC
