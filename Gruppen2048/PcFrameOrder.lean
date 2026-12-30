module

public import Gruppen2048.Forms
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Geordnete Paare verschiedener, von null verschiedener Vektoren. -/
abbrev Frame (d : ℕ) := {q : Vec d × Vec d // q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2}

/-- Die sechs geordneten Basen der von `x` und `y` erzeugten Ebene. -/
def orient {d : ℕ} (j : Fin 6) (x y : Vec d) : Vec d × Vec d :=
  match j.val with
  | 0 => (x,y)
  | 1 => (y,x)
  | 2 => (x,x+y)
  | 3 => (x+y,y)
  | 4 => (y,x+y)
  | _ => (x+y,x)

/-- Erst die lineare Abbildung anwenden, dann umorientieren. -/
def twist {d : ℕ} (T : Vec d →ₗ[F] Vec d) (j : Fin 6) (q : Frame d) : Vec d × Vec d :=
  orient j (T q.val.1) (T q.val.2)

/-! ### Skalare Hilfsaussagen über dem Körper mit zwei Elementen -/

theorem scalar_eq_of_add_eq_zero : ∀ a b : F, a + b = 0 → a = b := by decide

theorem scalar_right_zero : ∀ a b : F, a = a + b → b = 0 := by decide

theorem scalar_left_zero : ∀ a b : F, a + b = b → a = 0 := by decide

/-! ### Die entsprechenden Aussagen für Vektoren -/

theorem vec_eq_of_add_eq_zero {d : ℕ} {x y : Vec d} (h : x + y = 0) : x = y := by
  funext i
  exact scalar_eq_of_add_eq_zero (x i) (y i) (congrFun h i)

theorem vec_right_zero {d : ℕ} {x y : Vec d} (h : x = x + y) : y = 0 := by
  funext i
  exact scalar_right_zero (x i) (y i) (congrFun h i)

theorem vec_left_zero {d : ℕ} {x y : Vec d} (h : x + y = y) : x = 0 := by
  funext i
  exact scalar_left_zero (x i) (y i) (congrFun h i)

/-! ### Umorientierungen erhalten die Rahmenbedingung -/

theorem orient_good {d : ℕ} (j : Fin 6) (q : Frame d) :
    let p := orient j q.val.1 q.val.2
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := q
  have hx' : x ≠ 0 := hx
  have hy' : y ≠ 0 := hy
  have hxy' : x ≠ y := hxy
  have hs : x + y ≠ 0 := fun h => hxy' (vec_eq_of_add_eq_zero h)
  have h1 : x ≠ x + y := fun h => hy' (vec_right_zero h)
  have h2 : x + y ≠ y := fun h => hx' (vec_left_zero h)
  fin_cases j
  · exact ⟨hx', hy', hxy'⟩
  · exact ⟨hy', hx', hxy'.symm⟩
  · exact ⟨hx', hs, h1⟩
  · exact ⟨hs, hy', h2⟩
  · exact ⟨hy', hs, h2.symm⟩
  · exact ⟨hs, hx', h1.symm⟩

/-! ### Verknüpfung von Umorientierungen -/

/-- Skalare Fassung von `orient`. -/
def scalarOrient (j : Fin 6) (a b : F) : F × F :=
  match j.val with
  | 0 => (a,b)
  | 1 => (b,a)
  | 2 => (a,a+b)
  | 3 => (a+b,b)
  | 4 => (b,a+b)
  | _ => (a+b,a)

/-- Eine Zeile der Verknüpfungstafel. -/
def tableRow (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 6) (k : Fin 6) : Fin 6 :=
  match k.val with
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | _ => a₅

/-- Die Verknüpfungstafel: erst `j`, danach `k`. -/
def table (j : Fin 6) : Fin 6 → Fin 6 :=
  match j.val with
  | 0 => tableRow 0 1 2 3 4 5
  | 1 => tableRow 1 0 4 5 2 3
  | 2 => tableRow 2 5 0 4 3 1
  | 3 => tableRow 3 4 5 0 1 2
  | 4 => tableRow 4 3 1 2 5 0
  | _ => tableRow 5 2 3 1 0 4

set_option maxRecDepth 8192 in
theorem table_injective : ∀ j a b : Fin 6, table j a = table j b → a = b := by
  decide

set_option maxRecDepth 8192 in
theorem table_surjective : ∀ j b : Fin 6, ∃ a : Fin 6, table j a = b := by
  decide

/-- Jede Zeile der Tafel ist eine Permutation. -/
theorem table_bijective (j : Fin 6) : Function.Bijective (table j) :=
  ⟨fun a b h => table_injective j a b h, fun b => table_surjective j b⟩

set_option maxRecDepth 8192 in
theorem scalarOrient_comp : ∀ (j k : Fin 6) (a b : F),
    scalarOrient k (scalarOrient j a b).1 (scalarOrient j a b).2 =
      scalarOrient (table j k) a b := by
  decide

/-- Die erste Komponente von `orient` wird koordinatenweise berechnet. -/
theorem orient_fst_apply {d : ℕ} (j : Fin 6) (x y : Vec d) (i : Fin d) :
    (orient j x y).1 i = (scalarOrient j (x i) (y i)).1 := by
  fin_cases j <;> rfl

/-- Die zweite Komponente von `orient` wird koordinatenweise berechnet. -/
theorem orient_snd_apply {d : ℕ} (j : Fin 6) (x y : Vec d) (i : Fin d) :
    (orient j x y).2 i = (scalarOrient j (x i) (y i)).2 := by
  fin_cases j <;> rfl

/-- Explizite Verknüpfungsregel mittels der endlichen Tafel. -/
theorem orient_orient {d : ℕ} (j k : Fin 6) (x y : Vec d) :
    orient k (orient j x y).1 (orient j x y).2 = orient (table j k) x y := by
  apply Prod.ext
  · funext i
    rw [orient_fst_apply k (orient j x y).1 (orient j x y).2 i,
      orient_fst_apply j x y i, orient_snd_apply j x y i,
      scalarOrient_comp j k (x i) (y i), orient_fst_apply (table j k) x y i]
  · funext i
    rw [orient_snd_apply k (orient j x y).1 (orient j x y).2 i,
      orient_fst_apply j x y i, orient_snd_apply j x y i,
      scalarOrient_comp j k (x i) (y i), orient_snd_apply (table j k) x y i]

theorem orient_comp {d : ℕ} (j : Fin 6) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ (k : Fin 6) (x y : Vec d),
      let p := orient j x y
      orient k p.1 p.2 = orient (σ k) x y := by
  refine ⟨Equiv.ofBijective (table j) (table_bijective j), ?_⟩
  intro k x y
  exact orient_orient j k x y

/-! ### Vollständigkeit der sechs Umorientierungen -/

/-- Zugehörigkeit zu einer dreielementigen Liste als Fallunterscheidung. -/
theorem mem_three {α : Type*} {a b c u : α} (h : u ∈ [a, b, c]) :
    u = a ∨ u = b ∨ u = c := by
  simpa using h

theorem orient_of_mem {d : ℕ} (q r : Frame d)
    (hx : r.val.1 ∈ [q.val.1, q.val.2, q.val.1+q.val.2])
    (hy : r.val.2 ∈ [q.val.1, q.val.2, q.val.1+q.val.2]) :
    ∃ j : Fin 6, r.val = orient j q.val.1 q.val.2 := by
  have hne : r.val.1 ≠ r.val.2 := r.property.2.2
  rcases mem_three hx with h1 | h1 | h1
  · rcases mem_three hy with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨0, Prod.ext h1 h2⟩
    · exact ⟨2, Prod.ext h1 h2⟩
  · rcases mem_three hy with h2 | h2 | h2
    · exact ⟨1, Prod.ext h1 h2⟩
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨4, Prod.ext h1 h2⟩
  · rcases mem_three hy with h2 | h2 | h2
    · exact ⟨5, Prod.ext h1 h2⟩
    · exact ⟨3, Prod.ext h1 h2⟩
    · exact absurd (h1.trans h2.symm) hne

/-! ### Verträglichkeit mit linearen Abbildungen -/

/-- Umorientieren vertauscht mit linearen Abbildungen. -/
theorem orient_map {d : ℕ} (T : Vec d →ₗ[F] Vec d) (j : Fin 6) (x y : Vec d) :
    orient j (T x) (T y) = (T (orient j x y).1, T (orient j x y).2) := by
  have h : T x + T y = T (x + y) := (T.map_add x y).symm
  fin_cases j
  · rfl
  · rfl
  · exact Prod.ext rfl h
  · exact Prod.ext h rfl
  · exact Prod.ext rfl h
  · exact Prod.ext h rfl

/-- Für injektives `T` liefert `twist` wieder einen Rahmen. -/
theorem twist_good {d : ℕ} (T : Vec d →ₗ[F] Vec d) (hT : Function.Injective T)
    (j : Fin 6) (q : Frame d) :
    (twist T j q).1 ≠ 0 ∧ (twist T j q).2 ≠ 0 ∧ (twist T j q).1 ≠ (twist T j q).2 := by
  have h1 : T q.val.1 ≠ 0 := fun h =>
    q.property.1 (hT (h.trans T.map_zero.symm))
  have h2 : T q.val.2 ≠ 0 := fun h =>
    q.property.2.1 (hT (h.trans T.map_zero.symm))
  have h3 : T q.val.1 ≠ T q.val.2 := fun h => q.property.2.2 (hT h)
  exact orient_good j ⟨(T q.val.1, T q.val.2), h1, h2, h3⟩

end Gruppen2048.PC.Plane
