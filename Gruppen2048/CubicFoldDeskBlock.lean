module

public import Gruppen2048.CubicFoldDeskMove

/-! Große Trägerlisten werden in aufeinanderfolgende Intervalle von
Bitmasken zerlegt. Ein Abschnitt kann getrennt geprüft werden. Der
Anschluss benötigt nur die gemeinsame Grenze, Länge und Teilsumme. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Desk

variable {d e : ℕ} {P : First d} {lo mid hi n m s t : ℕ} {gs : List ℕ}

def keys (d : ℕ) (us : List Item) := us.map fun u => spanMask d u.1

def sorted (hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (lo ≤ hi)
  | lo, x :: xs => decide (lo < x) && sorted hi x xs

theorem sorted_ok {xs : List ℕ} (h : sorted hi lo xs = true) :
    lo ≤ hi ∧ xs.Nodup ∧ ∀ x ∈ xs, lo < x ∧ x ≤ hi := by
  induction xs generalizing lo with
  | nil => simpa [sorted] using h
  | cons x xs ih =>
    rw [sorted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hn,hb⟩ := ih h.2
    refine ⟨h.1.le.trans hl,List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · exact fun hm => (hb x hm).1.false
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨h.1,hl⟩
      · exact ⟨h.1.trans (hb y hy).1,(hb y hy).2⟩

def Block (P : First d) (e lo hi n s : ℕ) : Prop :=
  ∃ us : List Item, us.length = n ∧ (us.map Prod.snd).sum = s ∧
    (∀ u ∈ us, Valid P e u) ∧ lo ≤ hi ∧ (keys d us).Nodup ∧
      ∀ x ∈ keys d us, lo < x ∧ x ≤ hi

theorem Block.join (a : Block P e lo mid n s) (b : Block P e mid hi m t) :
    Block P e lo hi (n+m) (s+t) := by
  obtain ⟨u,hn,hs,hu,hl,hnu,hbu⟩ := a
  obtain ⟨v,hm,ht,hv,hr,hnv,hbv⟩ := b
  refine ⟨u ++ v,by rw [List.length_append,hn,hm],
    by rw [List.map_append,List.sum_append,hs,ht],?_,hl.trans hr,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hu x) (hv x)
  · rw [show keys d (u ++ v) = keys d u ++ keys d v from List.map_append,
      List.nodup_append]
    exact ⟨hnu,hnv,fun x hx y hy he => (hbv y hy).1.not_ge (he ▸ (hbu x hx).2)⟩
  · intro x hx
    rw [show keys d (u ++ v) = keys d u ++ keys d v from List.map_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(hbu x hx).1,(hbu x hx).2.trans hr⟩
    · exact ⟨hl.trans_lt (hbv x hx).1,(hbv x hx).2⟩

theorem Block.total (hg : DualColumns P gs) (he : e ≤ 6) (he' : min e (d+1) ≤ 5)
    (a : Block P e lo hi n s) (hc : n = supportCount d e gs) :
    Intrinsic.higherSum e P = s := by
  obtain ⟨us,hn,hs,hu,_,hd,_⟩ := a
  let inst := Fintype.ofFinite (Supports P e)
  let : Fintype (Subtype (allowedSupport P e)) := inst
  rw [higher_sum P he,← hs]
  exact (verified_sum (p := allowedSupport P e)
    us (fun a => carrier d a.1) Prod.snd (highPart P e)
    (distinct_carriers d us Prod.fst hd) (hn.trans (hc.trans (supportCount_eq hg he')))
    (fun a ha => (hu a ha).1) (fun a ha => (hu a ha).2)).symm

end Gruppen2048.Binary.Third.Pairing.Fold.Desk
