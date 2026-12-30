module

public import Gruppen2048.PcMarkQuick
public import Gruppen2048.PcSeparate

/-!
# Schnelle Prüfung der Isomorphiezeugen eines Verzweigungsschritts

Die Liste der Vertreter und die Abdeckung aller zulässigen Erweiterungen
werden wie in `Batch.check` geprüft. Die Zugehörigkeit eines Ziels zur
Vertreterliste sichert seine Realisierbarkeit und erlaubt damit die schnelle
Multiplikation bei der Prüfung der Bilder und Urbilder.
-/

@[expose] public section

namespace Gruppen2048.PC

def Witness.quick (rs : Code) (reps : List ℕ) (w : Witness) : Bool :=
  reps.contains w.dst &&
    Mark.quickMap (liftCode rs w.src) (liftCode rs w.dst) w.images w.pre

def Batch.quick (t : Code → ℕ → Bool) (rs : Code) (c : Batch) : Bool :=
  let bs := (normalBits rs).filter (t rs)
  c.reps.all (bs.contains ·) && c.maps.all (Witness.quick rs c.reps) &&
    bs.all fun b => c.reps.contains b || c.maps.any (fun w => w.src == b)

theorem Batch.of_quick {t : Code → ℕ → Bool} {rs : Code} {c : Batch}
    (hb : Bounded rs) (hc : c.quick t rs = true) : c.check t rs = true := by
  simp only [Batch.quick, Batch.check, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, List.mem_filter] at hc ⊢
  refine ⟨⟨hc.1.1, ?_⟩, hc.2⟩
  intro w hw
  have hm := hc.1.2 w hw
  simp only [Witness.quick, Witness.check, Bool.and_eq_true, List.contains_iff_mem] at hm ⊢
  have hr := normal_sound hb (hc.1.1 w.dst hm.1).1
  obtain ⟨hmap,hcover⟩ := Mark.quickMap_sound hr (liftCode_bounded hb w.dst) hm.2
  exact ⟨⟨hm.1,hmap⟩,hcover⟩

end Gruppen2048.PC
