module

public import Gruppen2048.FlatCheck
public import Gruppen2048.FlatCount

/-! Eine bereits vollständige, getrennte Liste von Präsentationen
darf auch als Zählzertifikat für eine einzelne der beiden Familien
benutzt werden. Die Ordnung muss dabei nicht 2048 sein. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC

variable {d k e h : ℕ} {cs : List Code} {test : Code → ℕ → Bool}

theorem count_codes {I : Type} (ls : List Code) (R : I → Code → Prop)
    (all : ∀ i, ∃ r ∈ ls, R i r) (onto : ∀ r ∈ ls, ∃ i, R i r)
    (sep : ∀ i j r, R i r → R j r → i = j)
    (apart : ls.Pairwise Apart)
    (single : ∀ i r s, R i r → R i s → ¬ Apart r s) : Nat.card I = ls.length := by
  have hex (i : I) : ∃ n : Fin ls.length, R i (ls.get n) := by
    obtain ⟨r,hr,h⟩ := all i
    obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨n,h⟩
  choose f hf using hex
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      have hi := hf i
      rw [h] at hi
      exact sep _ _ _ hi (hf j)
    · intro n
      obtain ⟨i,hi⟩ := onto _ (List.get_mem ls n)
      refine ⟨i,Fin.ext ?_⟩
      rcases lt_trichotomy (f i).val n.val with h|h|h
      · exact (single _ _ _ (hf i) hi (List.pairwise_iff_getElem.mp apart _ _ _ _ h)).elim
      · exact h
      · exact (single _ _ _ hi (hf i) (List.pairwise_iff_getElem.mp apart _ _ _ _ h)).elim
  exact (Nat.card_congr (Equiv.ofBijective f hb)).trans (Nat.card_fin _)

theorem flat_stage (hs : Stage (layers d e h) test cs) (ha : cs.Pairwise Apart)
    (hh : h ≤ 1) (hc : cs.all checked = true) :
    Nat.card (Labels d e h) = (cs.filter fun r => !long r).length := by
  let c := catalog d e h
  apply count_codes _ (fun i : c.I => HasCode (c.entry i).H)
  · intro i
    have hg := (c.entry i).shape
    obtain ⟨r,hr,⟨xs,hp⟩⟩ := hs.cover _ hg.size
    have hl := check_iff hg.size hh hp (hs.ready _ hr).1 (List.all_eq_true.mp hc _ hr)
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,xs,hp⟩
    cases hx : long r
    · rfl
    · exact (hl.mp hx hg.skip).elim
  · intro r hr
    obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
    obtain ⟨G,_,hg,xs,hp⟩ := hs.sound _ hr
    have := hp.finite
    have he := check_iff hg hh hp (hs.ready _ hr).1 (List.all_eq_true.mp hc _ hr)
    have hskip : Skip G 2 := by
      by_contra hn
      simp [he.mpr hn] at hl
    obtain ⟨i,⟨a⟩⟩ := c.complete G ⟨hg,hskip⟩
    exact ⟨i,HasCode.iso ⟨_,hp⟩ a.symm⟩
  · exact fun i j _ hi hj => c.apart i j (HasCode.equiv hi hj)
  · exact ha.filter _
  · exact fun _ _ _ hi hj hap => hap hi hj

variable {G : Type} [Group G]

theorem chain_shape (hs : HasShape G (layers d (k+1) h)) : Chain.Shape G d k h := by
  have h1 : Nat.card (series G 1) = 2^(h+2+(k+1)) := by
    rw [hs]; simp [layers,List.sum_replicate,add_comm]
  have h2 : Nat.card (series G 2) = 2^(h+2) := by
    rw [hs]; simp [layers,List.sum_replicate]
  refine ⟨?_,h1,h2⟩
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (series G 1)
  rw [shape_card hs,show (layers d (k+1) h).sum = d + (h+2+(k+1)) by
    simp [layers,List.sum_replicate,add_comm],h1,pow_add] at hc
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hc.symm

theorem chain_layers [Finite G] (t : Chain.Tail G) (s : Chain.Shape G d k h) :
    HasShape G (layers d (k+1) h) := by
  obtain ⟨D,hD,F,hF⟩ := s.model t
  have hp := Chain.proper_of hD F hF
  intro i
  match i with
  | 0 =>
    rw [series_zero,Subgroup.card_top,s.card,List.drop_zero]
    rw [show (layers d (k+1) h).sum = d+k+h+3 by simp [layers,List.sum_replicate]; omega]
  | 1 =>
    rw [s.second]
    simp [layers,List.sum_replicate,add_comm]
  | i+2 =>
    simp only [layers,List.drop_succ_cons,List.drop_replicate,List.sum_replicate,smul_eq_mul,mul_one]
    rw [Chain.deeper_of hD hp F i,Nat.card_zpowers]
    by_cases hi : i ≤ h+2
    · rw [orderOf_pow_of_dvd (by positivity) (by rw [Chain.order_root hD F]; exact pow_dvd_pow 2 (by omega)),Chain.order_root hD F,Nat.pow_div (by omega) (by decide)]
      congr 1; omega
    · have hq : (F ⟨1,0,0⟩)^(2^(i+1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [Chain.order_root hD F]; exact pow_dvd_pow 2 (by omega))
      rw [hq,orderOf_one,Nat.sub_eq_zero_of_le (by omega : h+2 ≤ i),pow_zero]

theorem cyclic_stage (hs : Stage (layers d (k+1) h) test cs) (ha : cs.Pairwise Apart)
    (hh : h ≤ 1) (hc : cs.all checked = true) :
    Nat.card (Chain.FallTypes 0 d k) = (cs.filter long).length := by
  rw [← Chain.switch_card' (Chain.tw h),← Chain.fall_card]
  let I := {t : Types (2^(d+k+h+3)) // Chain.IsFall d k h t}
  let R (t : I) (r : Code) := ∃ a : Law (2^(d+k+h+3)), isoType a = t.val ∧ HasCode (Carrier a) r
  apply count_codes _ R
  · rintro ⟨_,a,rfl,t,s⟩
    have hg := chain_layers t s
    obtain ⟨r,hr,xs,hp⟩ := hs.cover _ hg
    have hl := (check_iff hg hh hp (hs.ready _ hr).1 (List.all_eq_true.mp hc _ hr)).mpr
      ((tail_iff hg).mp t)
    exact ⟨_,List.mem_filter.mpr ⟨hr,hl⟩,a,rfl,xs,hp⟩
  · intro r hr
    obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
    obtain ⟨G,_,hg,xs,hp⟩ := hs.sound _ hr
    have := hp.finite
    obtain ⟨a,⟨i⟩⟩ := represented G (chain_shape hg).card
    have ha := hg.iso i.symm
    obtain ⟨ys,hy⟩ := HasCode.iso ⟨_,hp⟩ i.symm
    have ht := (tail_iff ha).mpr ((check_iff ha hh hy (hs.ready _ hr).1
      (List.all_eq_true.mp hc _ hr)).mp hl)
    exact ⟨⟨_,a,rfl,ht,chain_shape ha⟩,a,rfl,ys,hy⟩
  · rintro i j _ ⟨a,ha,hr⟩ ⟨b,hb,hs⟩
    exact Subtype.ext (ha.symm.trans (((isoType_eq_iff _ _).mpr (HasCode.equiv hr hs)).trans hb))
  · exact ha.filter _
  · rintro i r s ⟨a,ha,hr⟩ ⟨b,hb,hs⟩ hap
    obtain ⟨j⟩ := (isoType_eq_iff _ _).mp (ha.trans hb.symm)
    exact hap (HasCode.iso hr j) hs

end Gruppen2048.Flat
