module

public import Gruppen2048.PcBase
public import Gruppen2048.PcLaw
public import Gruppen2048.PcBound
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Logic.Equiv.Basic

/-! Universelle Eigenschaft binärer polyzyklischer Präsentationen.

Ist `G` durch `rs` mit Erzeugern `xs` präsentiert und erfüllen `ys` in `H`
dieselben Relationen, so gibt es genau einen Homomorphismus `G →* H`, der
`xs` auf `ys` abbildet. Die Voraussetzung `Bounded rs` wird nirgends
gebraucht, da Bitwörter nur modulo `2 ^ rs.length` zählen. -/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {rs : Code} {xs : List G} {ys : List H}

/-! ### Normalwörter -/

/-- Bitwörter hängen nur vom Rest modulo `2 ^ rs.length` ab. -/
theorem Relations.word_mod_code (hr : Relations rs xs) (n : ℕ) :
    word xs (n % 2 ^ rs.length) = word xs n := by
  rw [← Relations.length hr]
  exact word_mod xs n

/-- Jedes Element einer präsentierten Gruppe ist ein Bitwort. -/
theorem Presents.exists_word_eq (hp : Presents rs xs) (g : G) :
    ∃ n : ℕ, word xs n = g := by
  obtain ⟨n, hn⟩ := hp.bij.2 g
  exact ⟨n.val, hn⟩

/-- Die Nummerierung der Gruppenelemente durch ihre Normalwörter. -/
noncomputable def Presents.indexEquiv (hp : Presents rs xs) :
    Fin (2 ^ rs.length) ≃ G :=
  Equiv.ofBijective (fun n : Fin (2 ^ rs.length) => word xs n.val) hp.bij

theorem Presents.indexEquiv_apply (hp : Presents rs xs) (n : Fin (2 ^ rs.length)) :
    hp.indexEquiv n = word xs n.val := rfl

/-! ### Konstruktion des Homomorphismus -/

/-- Die zugrunde liegende Abbildung: Normalwort ablesen und in `ys` auswerten. -/
noncomputable def Presents.liftFun (hp : Presents rs xs) (ys : List H) (g : G) : H :=
  word ys (hp.indexEquiv.symm g).val

theorem Presents.liftFun_word (hp : Presents rs xs) (h : Relations rs ys) (n : ℕ) :
    hp.liftFun ys (word xs n) = word ys n := by
  have hlt : n % 2 ^ rs.length < 2 ^ rs.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hn : hp.indexEquiv.symm (word xs n) = ⟨n % 2 ^ rs.length, hlt⟩ := by
    rw [Equiv.symm_apply_eq, Presents.indexEquiv_apply]
    exact (Relations.word_mod_code hp.rels n).symm
  unfold Presents.liftFun
  rw [hn]
  exact Relations.word_mod_code h n

theorem Presents.liftFun_one (hp : Presents rs xs) (h : Relations rs ys) :
    hp.liftFun ys 1 = 1 := by
  have h0 := hp.liftFun_word h 0
  simpa only [word_zero] using h0

theorem Presents.liftFun_mul (hp : Presents rs xs) (h : Relations rs ys) (a b : G) :
    hp.liftFun ys (a * b) = hp.liftFun ys a * hp.liftFun ys b := by
  obtain ⟨m, rfl⟩ := hp.exists_word_eq a
  obtain ⟨n, rfl⟩ := hp.exists_word_eq b
  rw [← Relations.word_mul hp.rels m n, hp.liftFun_word h (mul rs m n),
    hp.liftFun_word h m, hp.liftFun_word h n, Relations.word_mul h m n]

/-- Der durch die Bilder `ys` der Erzeuger bestimmte Homomorphismus. -/
noncomputable def Presents.lift (hp : Presents rs xs) (h : Relations rs ys) : G →* H where
  toFun := hp.liftFun ys
  map_one' := hp.liftFun_one h
  map_mul' := hp.liftFun_mul h

/-- Der Homomorphismus schickt jedes Bitwort in `xs` auf dasselbe Bitwort in `ys`. -/
theorem Presents.lift_word (hp : Presents rs xs) (h : Relations rs ys) (n : ℕ) :
    hp.lift h (word xs n) = word ys n :=
  hp.liftFun_word h n

/-- Der Homomorphismus schickt die Erzeuger `xs` der Reihe nach auf `ys`. -/
theorem Presents.map_lift (hp : Presents rs xs) (h : Relations rs ys) :
    xs.map (hp.lift h) = ys := by
  have hx := Relations.length hp.rels
  have hy := Relations.length h
  apply List.ext_getElem
  · rw [List.length_map, hx, hy]
  · intro j h₁ h₂
    have hj : j < xs.length := by
      rw [hx, ← hy]
      exact h₂
    rw [List.getElem_map, ← word_single xs j hj, hp.lift_word h, word_single ys j h₂]

/-! ### Extensionalität und Eindeutigkeit -/

/-- Homomorphismen mit gleicher Bilderliste der Erzeuger sind gleich. -/
theorem Presents.hom_ext_map (hp : Presents rs xs) {f g : G →* H}
    (hfg : xs.map f = xs.map g) : f = g := by
  apply MonoidHom.ext
  intro a
  obtain ⟨n, rfl⟩ := hp.exists_word_eq a
  rw [← word_map f xs n, ← word_map g xs n, hfg]

/-- Homomorphismen, die auf allen Erzeugern übereinstimmen, sind gleich. -/
theorem Presents.hom_ext (hp : Presents rs xs) {f g : G →* H}
    (hfg : ∀ x ∈ xs, f x = g x) : f = g :=
  hp.hom_ext_map (List.map_congr_left hfg)

/-- Extensionalität in Indexform. -/
theorem Presents.hom_ext_getElem (hp : Presents rs xs) {f g : G →* H}
    (hfg : ∀ (j : ℕ) (hj : j < xs.length), f (xs[j]'hj) = g (xs[j]'hj)) : f = g := by
  apply hp.hom_ext
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact hfg j hj

/-- Jeder Homomorphismus mit den Erzeugerbildern `ys` ist gleich `lift`. -/
theorem Presents.eq_lift (hp : Presents rs xs) (h : Relations rs ys) {f : G →* H}
    (hf : xs.map f = ys) : f = hp.lift h :=
  hp.hom_ext_map (Eq.trans hf (hp.map_lift h).symm)

/-- Universelle Eigenschaft der Präsentation. -/
theorem Presents.existsUnique_hom (hp : Presents rs xs) (h : Relations rs ys) :
    ∃! f : G →* H, xs.map f = ys := by
  refine ExistsUnique.intro (hp.lift h) (hp.map_lift h) ?_
  intro f hf
  exact hp.eq_lift h hf

/-! ### Isomorphie bei gleicher Präsentation -/

/-- Die beiden Homomorphismen zwischen gleich präsentierten Gruppen sind
zueinander invers. -/
theorem Presents.lift_lift (hp : Presents rs xs) (hq : Presents rs ys) (a : G) :
    hq.lift hp.rels (hp.lift hq.rels a) = a := by
  obtain ⟨n, rfl⟩ := hp.exists_word_eq a
  rw [hp.lift_word hq.rels n, hq.lift_word hp.rels n]

/-- Der Isomorphismus zwischen zwei Gruppen mit derselben Präsentation. -/
noncomputable def Presents.mulEquiv (hp : Presents rs xs) (hq : Presents rs ys) :
    G ≃* H where
  toFun := hp.lift hq.rels
  invFun := hq.lift hp.rels
  left_inv := fun a => hp.lift_lift hq a
  right_inv := fun b => hq.lift_lift hp b
  map_mul' := fun a b => (hp.lift hq.rels).map_mul a b

theorem Presents.mulEquiv_apply (hp : Presents rs xs) (hq : Presents rs ys) (a : G) :
    hp.mulEquiv hq a = hp.lift hq.rels a := rfl

theorem Presents.mulEquiv_word (hp : Presents rs xs) (hq : Presents rs ys) (n : ℕ) :
    hp.mulEquiv hq (word xs n) = word ys n := by
  rw [hp.mulEquiv_apply hq]
  exact hp.lift_word hq.rels n

theorem Presents.map_mulEquiv (hp : Presents rs xs) (hq : Presents rs ys) :
    xs.map (hp.mulEquiv hq) = ys :=
  Eq.trans (List.map_congr_left fun a _ => hp.mulEquiv_apply hq a) (hp.map_lift hq.rels)

/-- Gruppen mit derselben Präsentation sind isomorph, verträglich mit den Erzeugern. -/
theorem Presents.exists_mulEquiv (hp : Presents rs xs) (hq : Presents rs ys) :
    ∃ e : G ≃* H, xs.map e = ys :=
  ⟨hp.mulEquiv hq, hp.map_mulEquiv hq⟩

/-! ### Transport von Präsentationen -/

/-- Homomorphismen erhalten die Relationen. -/
theorem Relations.map_hom (f : G →* H) :
    ∀ {rs : Code} {xs : List G}, Relations rs xs → Relations rs (xs.map f)
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | r :: rs, x :: xs, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have g2 : f x ^ 2 = word (xs.map f) r.sq := by
      rw [word_map, ← h2, map_pow]
    have g3 : (xs.map f).map (fun y => f x * y * (f x)⁻¹) =
        r.images.map (word (xs.map f)) := by
      calc (xs.map f).map (fun y => f x * y * (f x)⁻¹)
          = (xs.map (fun y => x * y * x⁻¹)).map f := by
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro y _
            simp
        _ = (r.images.map (word xs)).map f := by rw [h3]
        _ = r.images.map (word (xs.map f)) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro n _
            exact (word_map f xs n).symm
    exact ⟨Relations.map_hom f h1, g2, g3⟩

/-- Isomorphismen übertragen Präsentationen. -/
theorem Presents.map_equiv (hp : Presents rs xs) (e : G ≃* H) :
    Presents rs (xs.map e) where
  rels := Relations.map_hom e.toMonoidHom hp.rels
  bij := by
    have he : (fun n : Fin (2 ^ rs.length) => word (xs.map e) n.val) =
        e ∘ (fun n : Fin (2 ^ rs.length) => word xs n.val) :=
      funext fun n => word_map e.toMonoidHom xs n.val
    rw [he]
    exact e.bijective.comp hp.bij

/-- Kriterium für das Zählen von Isomorphieklassen: `H` ist genau dann zu `G`
isomorph, wenn `H` Erzeuger mit derselben Präsentation besitzt. -/
theorem Presents.nonempty_mulEquiv_iff (hp : Presents rs xs) :
    Nonempty (G ≃* H) ↔ ∃ zs : List H, Presents rs zs := by
  constructor
  · rintro ⟨e⟩
    exact ⟨xs.map e, hp.map_equiv e⟩
  · rintro ⟨zs, hq⟩
    exact ⟨hp.mulEquiv hq⟩

end Gruppen2048.PC
