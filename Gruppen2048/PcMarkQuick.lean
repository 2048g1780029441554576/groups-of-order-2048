module

public import Gruppen2048.PcSquaresFast
public import Gruppen2048.PcMarkWords

/-!
# Schnelle Prüfung der Erzeugerbilder

Die Einträge der Bilderliste müssen Normalwörter sein. Bei jeder
Wortauswertung bleibt auch das Teilprodukt im zulässigen Bereich. Deshalb
kann sowohl der Relationstest als auch die Auswertung der Urbilder die
beschleunigte Multiplikation verwenden.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G : Type} [Group G] {rs : Code} {xs : List G}

/-- Die schnelle Auswertung stimmt bei beschränkten Bildern für jedes Wort
mit der gewöhnlichen Auswertung überein. -/
theorem eval_fast (hp : Presents rs xs) (hb : Bounded rs)
    (a : List ℕ) (ha : ∀ i ∈ a, i < 2 ^ rs.length) (i : ℕ) :
    eval (Quick.fast rs) a i = eval (mul rs) a i := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    rw [List.forall_mem_cons] at ha
    rw [eval, eval, ih ha.2]
    split
    · exact Quick.fast_eq hp.rels hp.unique hb _ _ (hb.eval_lt ha.2 _) ha.1
    · rfl

/-- Der beschleunigte Relationstest liefert dasselbe Ergebnis wie `isMap`. -/
theorem checks_fast (hp : Presents rs xs) (hb : Bounded rs)
    (ss : Code) (a : List ℕ) (ha : ∀ i ∈ a, i < 2 ^ rs.length) :
    checks (Quick.fast rs) ss a = isMap ss rs a := by
  unfold isMap
  induction ss generalizing a with
  | nil => cases a <;> rfl
  | cons r ss ih =>
    cases a with
    | nil => rfl
    | cons x a =>
      rw [List.forall_mem_cons] at ha
      have prod := Quick.fast_eq hp.rels hp.unique hb
      have hleft : a.map (Quick.fast rs x) = a.map (mul rs x) :=
        List.map_congr_left fun y hy => prod x y ha.1 (ha.2 y hy)
      have hright :
          r.images.map (fun v => Quick.fast rs (eval (Quick.fast rs) a v) x) =
          r.images.map (fun v => mul rs (eval (mul rs) a v) x) := by
        apply List.map_congr_left
        intro v _
        rw [eval_fast hp hb a ha.2 v, prod _ x (hb.eval_lt ha.2 v) ha.1]
      rw [checks, checks, ih a ha.2, prod x x ha.1 ha.1, eval_fast hp hb a ha.2,
        hleft, hright]

namespace Mark

/-- Die Bilder erfüllen die Relationen von `ss`, und die angegebenen
Urbilder ergeben alle Erzeuger von `rs`. -/
def quickMap (ss rs : Code) (a pre : Images) : Bool :=
  a.all (fun i => decide (i < 2 ^ rs.length)) && checks (Quick.fast rs) ss a &&
    (pre.map (eval (Quick.fast rs) a) == ident rs.length)

/-- Der beschleunigte Test beweist die beiden üblichen Bedingungen. -/
theorem quickMap_sound {rs ss : Code} {a pre : Images}
    (hr : Realizes rs) (hb : Bounded rs) (hm : quickMap ss rs a pre = true) :
    isMap ss rs a = true ∧ covers rs a pre = true := by
  obtain ⟨H,_,ys,hp⟩ := hr
  simp only [quickMap, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨ha,hc⟩,hp'⟩ := hm
  rw [checks_fast hp hb ss a ha] at hc
  rw [funext (eval_fast hp hb a ha)] at hp'
  exact ⟨hc,hp'⟩

end Mark
end Gruppen2048.PC
