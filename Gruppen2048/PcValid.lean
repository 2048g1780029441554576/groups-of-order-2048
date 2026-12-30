module

public import Gruppen2048.PcCheck
public import Gruppen2048.PcConstruct
public import Gruppen2048.PcAction

/-!
Der numerische Konsistenztest ist notwendig und hinreichend. Die Konstruktion
einer Gruppe benötigt keine vorherige Aufzählung aller Produkte.
-/

@[expose] public section

namespace Gruppen2048.PC

theorem realizes_of_ok {rs : Code} (h : ok rs = true) : Realizes rs := by
  induction rs with
  | nil => exact realizes_nil
  | cons r rs ih =>
    simp only [ok, okStep, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨H, inst, xs, hp⟩ := ih h.1
    obtain ⟨τ,hτ,hc,hi⟩ := hp.action r (hp.rels.of_checks h.2.1.1) h.2.1.2 h.2.2
    exact ⟨_, _, _, hp.cons r τ hτ hc hi⟩

variable {H : Type} [Group H] {rs : Code} {xs : List H}

private theorem map_powers (hr : Relations rs xs) :
    (List.range rs.length).map (fun i => word xs (2^i)) = xs := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hr.length]
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, word_single xs i h2]

private theorem action_check (r : Row) (x : H) (hr : Relations rs xs) (hu : UniqueWords rs xs)
    (hb : Bounded rs) (hs : r.sq < 2 ^ rs.length) (hi : ∀ a ∈ r.images, a < 2 ^ rs.length)
    (hx : x^2 = word xs r.sq)
    (hc : xs.map (fun y => x * y * x⁻¹) = r.images.map (word xs)) :
    okStep r rs = true := by
  let c : H →* H := (MulAut.conj x).toMonoidHom
  have hc' : xs.map c = r.images.map (word xs) := hc
  have he (n : ℕ) : word xs (eval (mul rs) r.images n) = c (word xs n) := by
    rw [hr.word_eval, ← hc', word_map]
  simp only [okStep, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨hr.to_checks hu hb hi (hc' ▸ hr.map_hom c), hu (hb.eval_lt hi _) hs ?_⟩,
    hu.lists ?_ ?_ ?_⟩
  · rw [he, ← hx]
    change x * x ^ 2 * x⁻¹ = x ^ 2
    simp [pow_two, mul_assoc]
  · rw [List.forall_mem_map]
    exact fun _ _ => hb.mul_lt (hb.eval_lt hi _) hs
  · rw [List.forall_mem_map]
    exact fun i hi' => hb.mul_lt hs (Nat.pow_lt_pow_right (by decide : 1 < 2) (List.mem_range.mp hi'))
  · have hcc (y : H) : c (c y) * word xs r.sq = word xs r.sq * y := by
      rw [← hx]
      change x * (x * y * x⁻¹) * x⁻¹ * x ^ 2 = x ^ 2 * y
      simp [pow_two, mul_assoc]
    simp only [List.map_map, Function.comp_def, hr.word_mul, he]
    calc
      _ = (r.images.map (word xs)).map (fun y => c y * word xs r.sq) := by rw [List.map_map]; rfl
      _ = xs.map (word xs r.sq * ·) := by
        rw [← hc', List.map_map]
        exact List.map_congr_left (fun y _ => hcc y)
      _ = _ := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (word xs r.sq * ·)) (map_powers hr).symm

theorem Relations.ok (hr : Relations rs xs) (hu : UniqueWords rs xs) (hb : Bounded rs) :
    PC.ok rs = true := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Relations] at hr
      rw [Bounded] at hb
      exact Bool.and_eq_true_iff.mpr ⟨ih hr.1 hu.tail hb.1,
        action_check r x hr.1 hu.tail hb.1 hb.2.2.1 hb.2.2.2 hr.2.1 hr.2.2⟩

theorem ok_iff (hb : Bounded rs) : ok rs = true ↔ Realizes rs := by
  refine ⟨realizes_of_ok, ?_⟩
  rintro ⟨_, _, _, hp⟩
  exact hp.rels.ok hp.unique hb

end Gruppen2048.PC
