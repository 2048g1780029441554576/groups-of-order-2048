module

public import Gruppen2048.AffineView

/-!
# Die ebenen Endfälle mit verschwindender Polarform

Jeder Schnitt ist affin-linear. Ist er nicht konstant, darf man seine
Konstante unabhängig vom zweiten Schnitt auf null setzen. Die verbleibenden
Linearformen sind gleich oder linear unabhängig, sobald beide von null
verschieden sind. So entstehen höchstens sieben Normalformen.
-/

@[expose] public section

namespace Gruppen2048.Binary.AffineScalar.Sheets

variable {n : ℕ}

abbrev Form (n : ℕ) := Vec n →ₗ[F] F

def coord (n i : ℕ) : Form n :=
  if h : i < n then LinearMap.proj (φ := fun _ : Fin n => F) ⟨i,h⟩ else 0

theorem coord_ne {i : ℕ} (h : i < n) : coord n i ≠ 0 := by
  intro k
  have hh := LinearMap.congr_fun k (fun _ => 1)
  simp [coord, h] at hh

theorem coords_ne (h : 1 < n) : coord n 0 ≠ coord n 1 := by
  intro k
  have hh := LinearMap.congr_fun k (fun i => if i.val = 0 then 1 else 0)
  simp [coord, h, show 0 < n by omega] at hh

private theorem to_coord {l : Form n} (hl : l ≠ 0) :
    0 < n ∧ ∃ g : Vec n ≃ₗ[F] Vec n, ∀ x, l x = coord n 0 (g x) := by
  have hn := LinearMap.finrank_le_finrank_of_surjective (onto hl)
  rw [Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hn
  refine ⟨hn, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e,he⟩ := single_coords hl
    obtain ⟨g,hg⟩ := single_coords (coord_ne (i := 0) hn)
    refine ⟨e.symm.trans g, ?_⟩
    intro x
    obtain ⟨⟨b,y⟩, rfl⟩ := e.surjective x
    rw [LinearEquiv.trans_apply, e.symm_apply_apply, he, hg]

private theorem find_axis {l k : Form n} (hl : l ≠ 0) (hne : l ≠ k) :
    ∃ x, l x = 1 ∧ k x = 0 := by
  have hu : ∃ u, l u ≠ k u := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := onto hl 1
  rcases bit (k u) with h | h
  · exact ⟨u, bit_one (hu.trans_eq h), h⟩
  · have hh := (bit (l u)).resolve_right (hu.trans_eq h)
    rcases bit (k v) with j | j
    · exact ⟨v,hv,j⟩
    · exact ⟨u+v, by rw [map_add, hh, hv, zero_add], by rw [map_add, h, j, twice]⟩

private theorem two_coords {l k : Form n} (hl : l ≠ 0) (hk : k ≠ 0) (hne : l ≠ k) :
    1 < n ∧ ∃ g : Vec n ≃ₗ[F] Vec n,
      (∀ x, l x = coord n 0 (g x)) ∧ ∀ x, k x = coord n 1 (g x) := by
  obtain ⟨x,hx,hx'⟩ := find_axis hl hne
  obtain ⟨y,hy,hy'⟩ := find_axis hk (Ne.symm hne)
  let p := l.prod k
  let s := ((LinearMap.id : F →ₗ[F] F).smulRight x).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight y)
  have hs (a : F × F) : p (s a) = a := by
    change p (a.1 • x + a.2 • y) = a
    have px : p x = (1,0) := Prod.ext hx hx'
    have py : p y = (0,1) := Prod.ext hy' hy
    rw [map_add, map_smul, map_smul, px, py]
    ext <;> simp
  have hn := LinearMap.finrank_le_finrank_of_surjective (f := p) (fun a => ⟨s a, hs a⟩)
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hn
  refine ⟨hn, ?_⟩
  let p' := (coord n 0).prod (coord n 1)
  let x' : Vec n := fun i => if i.val = 0 then 1 else 0
  let y' : Vec n := fun i => if i.val = 1 then 1 else 0
  let s' := ((LinearMap.id : F →ₗ[F] F).smulRight x').coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight y')
  have hs' (a : F × F) : p' (s' a) = a := by
    change p' (a.1 • x' + a.2 • y') = a
    have px : p' x' = (1,0) := by simp [p', x', coord, show 0 < n by omega, show 1 < n by omega]
    have py : p' y' = (0,1) := by simp [p', y', coord, show 0 < n by omega, show 1 < n by omega]
    rw [map_add, map_smul, map_smul, px, py]
    ext <;> simp
  have hd : n = n-2 + Module.finrank F (F × F) := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨e,j,he,hj⟩ := ScalarUpper.split_map p s hs hd
  obtain ⟨e',j',he',hj'⟩ := ScalarUpper.split_map p' s' hs' hd
  let g := e.symm.trans e'
  have hg (u) : p u = p' (g u) := by
    obtain ⟨⟨b,z⟩, rfl⟩ := e.surjective u
    unfold g
    rw [LinearEquiv.trans_apply, e.symm_apply_apply, he, he', map_add, map_add, hs, hs', hj, hj']
  exact ⟨g, fun x => congrArg Prod.fst (hg x), fun x => congrArg Prod.snd (hg x)⟩

def pair (l : Form n) (a : F) (k : Form n) (c : F) : Sheets (Vec n) where
  f b x := if b = 0 then l x + a else k x + c
  same b x y := by
    by_cases h : b = 0
    · subst b; rfl
    · simp [h, B, norm, polar]
  bil x y z := by simp [B, norm, polar]

@[simp] theorem pair_f_zero (l : Form n) (a : F) (k : Form n) (c : F) :
    (pair l a k c).f 0 = fun x => l x + a := by simp [pair]

@[simp] theorem pair_f_one (l : Form n) (a : F) (k : Form n) (c : F) :
    (pair l a k c).f 1 = fun x => k x + c := by simp [pair]

theorem pair_flat (l : Form n) (a : F) (k : Form n) (c : F) : (pair l a k c).Flat := by
  intro x y
  simp [B, norm, polar]

theorem pair_agree (l : Form n) (a : F) (k : Form n) (c : F) :
    (pair l a k c).Agree ↔ l = k := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    simpa [norm] using h x (pair_flat l a k c x) 0 1
  · rintro rfl x _ b c'
    rcases bit b with rfl | rfl <;> rcases bit c' with rfl | rfl <;> simp [norm]

private theorem flat_pair (p : Sheets (Vec n)) (hp : p.Flat) :
    ∃ (l : Form n) (a : F) (k : Form n) (c : F), Rel p (pair l a k c) := by
  let l := fun b => AddMonoidHom.toZModLinearMap 2 ({
    toFun := norm (p.f b)
    map_zero' := sub_self _
    map_add' := fun x y => by rw [norm_add, p.same b, hp x y, add_zero]
  } : Vec n →+ F)
  refine ⟨l 0, p.f 0 0, l 1, p.f 1 0, 0, LinearEquiv.refl _ _, fun _ => 0, ?_⟩
  intro b x
  have hh (i : F) : l i x + p.f i 0 = p.f i x := sub_add_cancel _ _
  rcases bit b with rfl | rfl <;> simp [hh]

private theorem pair_swap (l : Form n) (a : F) (k : Form n) (c : F) :
    Rel (pair l a k c) (pair k c l a) := by
  refine ⟨1, LinearEquiv.refl _ _, fun _ => 0, ?_⟩
  intro b x
  rcases bit b with rfl | rfl <;> simp [twice]

private theorem pair_change {l k l' k' : Form n} {a c a' c' : F}
    (g : Vec n ≃ₗ[F] Vec n) (h : ∀ x, l x = l' (g x)) (h' : ∀ x, k x = k' (g x))
    (ha : a = a' ∨ l' ≠ 0) (hc : c = c' ∨ k' ≠ 0) :
    Rel (pair l a k c) (pair l' a' k' c') := by
  have aux {a b : F} {f : Form n} (H : a = b ∨ f ≠ 0) : ∃ u, f u + b = a := by
    rcases H with rfl | H
    · exact ⟨0, by simp⟩
    · obtain ⟨u,hu⟩ := onto H (a-b)
      exact ⟨u, by rw [hu, sub_add_cancel]⟩
  obtain ⟨u,hu⟩ := aux ha
  obtain ⟨v,hv⟩ := aux hc
  refine ⟨0, g, fun b => if b = 0 then u else v, ?_⟩
  intro b x
  rcases bit b with rfl | rfl <;> simp [map_add, h, h', add_assoc, hu, hv]

def model (n : ℕ) : Fin 7 → Sheets (Vec n)
  | 0 => pair 0 0 0 0
  | 1 => pair 0 0 0 1
  | 2 => pair 0 1 0 1
  | 3 => pair 0 0 (coord n 0) 0
  | 4 => pair 0 1 (coord n 0) 0
  | 5 => pair (coord n 0) 0 (coord n 0) 0
  | 6 => pair (coord n 0) 0 (coord n 1) 0

def flatCount (n : ℕ) := if n = 0 then 3 else if n = 1 then 6 else 7

theorem flatCount_le (n : ℕ) : flatCount n ≤ 7 := by unfold flatCount; split_ifs <;> omega

theorem model_flat (i : Fin 7) : (model n i).Flat := by
  fin_cases i <;> exact pair_flat _ _ _ _

private theorem with_constant (a : F) (k : Form n) (c : F) :
    ∃ i : Fin 7, i.val < flatCount n ∧ Rel (pair 0 a k c) (model n i) := by
  by_cases hk : k = 0
  · subst k
    rcases bit a with rfl | rfl <;> rcases bit c with rfl | rfl
    · exact ⟨0, by unfold flatCount; split_ifs <;> decide, Rel.refl _⟩
    · exact ⟨1, by unfold flatCount; split_ifs <;> decide, Rel.refl _⟩
    · exact ⟨1, by unfold flatCount; split_ifs <;> decide, pair_swap _ _ _ _⟩
    · exact ⟨2, by unfold flatCount; split_ifs <;> decide, Rel.refl _⟩
  obtain ⟨hn,g,hg⟩ := to_coord hk
  have hr : Rel (pair 0 a k c) (pair 0 a (coord n 0) 0) :=
    pair_change g (fun _ => rfl) hg (.inl rfl) (.inr (coord_ne hn))
  rcases bit a with rfl | rfl
  · exact ⟨3, by simp [flatCount, hn.ne']; split_ifs <;> decide, hr⟩
  · exact ⟨4, by simp [flatCount, hn.ne']; split_ifs <;> decide, hr⟩

theorem flat_cover (p : Sheets (Vec n)) (hp : p.Flat) :
    ∃ i : Fin 7, i.val < flatCount n ∧ Rel p (model n i) := by
  obtain ⟨l,a,k,c,h⟩ := flat_pair p hp
  by_cases hl : l = 0
  · subst l
    obtain ⟨i,hi,hu⟩ := with_constant a k c
    exact ⟨i, hi, h.trans hu⟩
  by_cases hk : k = 0
  · subst k
    obtain ⟨i,hi,hu⟩ := with_constant c l a
    exact ⟨i, hi, h.trans ((pair_swap _ _ _ _).trans hu)⟩
  by_cases he : l = k
  · subst k
    obtain ⟨hn,g,hg⟩ := to_coord hl
    exact ⟨5, by simp [flatCount, hn.ne']; split_ifs <;> decide, h.trans
      (pair_change g hg hg (.inr (coord_ne hn)) (.inr (coord_ne hn)))⟩
  obtain ⟨hn,g,hg,hg'⟩ := two_coords hl hk he
  exact ⟨6, by simp [flatCount, show n ≠ 0 by omega, show n ≠ 1 by omega], h.trans
    (pair_change g hg hg' (.inr (coord_ne (by omega))) (.inr (coord_ne hn)))⟩

end Gruppen2048.Binary.AffineScalar.Sheets
