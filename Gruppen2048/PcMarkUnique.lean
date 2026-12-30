module

public import Gruppen2048.PcFamily
public import Gruppen2048.PcTerminal

/-!
# Eindeutigkeit der normierten Maske bei gleicher Projektion

Zwei Folgen von Hebungen derselben Erzeuger unterscheiden sich an jeder
Stelle höchstens um das Kernelement. Bei der Änderung der Hebungen
ändern sich die Relationsbits um eine Maske aus dem Bild von `delta`.
Sind beide Bitfolgen normiert, verschwindet diese Maske.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H]

/-- Eine Folge eindeutiger Normalwörter legt alle beschränkten Quadrat-
und Konjugationsregeln fest. -/
theorem UniqueWords.code_eq {rs ss : Code} {xs : List G} (hu : UniqueWords rs xs)
    (hp : Relations rs xs) (hq : Relations ss xs) (hb : Bounded rs) (hb' : Bounded ss) :
    rs = ss := by
  induction xs generalizing rs ss with
  | nil =>
    have hl := hp.length
    have hl' := hq.length
    rw [List.length_nil] at hl hl'
    rw [List.length_eq_zero_iff.mp hl.symm,List.length_eq_zero_iff.mp hl'.symm]
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases ss with
      | nil => contradiction
      | cons s ss =>
        have ht := ih hu.tail hp.1 hq.1 hb.1 hb'.1
        subst ss
        have hs : r.sq = s.sq :=
          hu.tail hb.2.2.1 hb'.2.2.1 (hp.2.1.symm.trans hq.2.1)
        have hi : r.images = s.images :=
          hu.tail.lists hb.2.2.2 hb'.2.2.2 (hp.2.2.symm.trans hq.2.2)
        cases r
        cases s
        simp_all only

/-- Jede andere Liste von Urbildern wird durch eine beschränkte Bitfolge
beschrieben. -/
theorem modify_of_map_eq {ys ws : List G} {z : G} (π : G →* H)
    (hk : ∀ x : G, π x = 1 ↔ x = 1 ∨ x = z) (he : ys.map π = ws.map π) :
    ∃ change < 2 ^ ys.length, ws = PC.modify ys z change := by
  induction ys generalizing ws with
  | nil =>
    have hw : ws = [] := by simpa using he.symm
    exact ⟨0,Nat.two_pow_pos _,hw⟩
  | cons y ys ih =>
    cases ws with
    | nil => simp at he
    | cons w ws =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at he
      obtain ⟨c,hc,rfl⟩ := ih he.2
      rcases eq_or_eq_mul_of_map_eq π z hk he.1.symm with rfl | rfl
      · exact ⟨Nat.bit false c, bit_lt_pow_succ hc, by
          rw [modify,testBit_zero_of_bit,shr_one_bit]; simp⟩
      · exact ⟨Nat.bit true c, bit_lt_pow_succ hc, by
          rw [modify,testBit_zero_of_bit,shr_one_bit]; simp⟩

theorem Presents.mark_unique {rs : Code} {b d : ℕ} {ys ws : List G} {z : G}
    (hp : Presents (liftCode rs b) (ys ++ [z])) (hq : Presents (liftCode rs d) (ws ++ [z]))
    (hb : Bounded rs) (hn : b ∈ normalBits rs) (hn' : d ∈ normalBits rs)
    (π : G →* H) (hz : z ≠ 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ x : G, π x = 1 ↔ x = 1 ∨ x = z) (he : ys.map π = ws.map π) :
    b = d ∧ ∃ change < 2 ^ rs.length, delta rs change = 0 ∧ ws = PC.modify ys z change := by
  obtain ⟨c,hl,heq⟩ := modify_of_map_eq π hk he
  have hlen : ys.length = rs.length := by simpa using hp.rels.length
  rw [hlen] at hl
  obtain ⟨hb0,_,hb1⟩ := (mem_solutions hb b (pivots rs)).mp hn
  obtain ⟨hd0,_,hd1⟩ := (mem_solutions hb d (pivots rs)).mp hn'
  have hr := hp.rels.modify hb hc (sq_of_ker_pair π hz hk) c
  rw [← heq] at hr
  have eq := hq.unique.code_eq hq.rels hr (liftCode_bounded hb d) (liftCode_bounded hb _)
  have he' := congrArg (liftBits rs) eq
  rw [liftBits_liftCode _ _ hd0,
    liftBits_liftCode _ _ (Nat.xor_lt_two_pow hb0 (delta_lt rs c))] at he'
  have hbd := normalize_unique hb b 0 c (by simpa using hb1) (by rwa [← he'])
  rw [delta_zero,Nat.xor_zero,← he'] at hbd
  refine ⟨hbd,c,hl,?_,heq⟩
  have h := kernel_xor_cancel b (delta rs c)
  rw [← he',← hbd,Nat.xor_self] at h
  exact h.symm

end Gruppen2048.PC
