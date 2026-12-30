module

public import Gruppen2048.CubicSmallShiftBatch

/-! Combine class proofs without requiring a common method of enumeration. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d n e h t k : ℕ} {ps : Places} {hp : GoodPlaces d n ps} {s : Family d e}
    {rs xs : List ℕ} {ts : List Ticket}

inductive Bundle (hp : GoodPlaces d n ps) (e h : ℕ) (rs : List ℕ) :
    List Ticket → List ℕ → Prop where
  | nil : Bundle hp e h rs [] []
  | cons {r z ts xs} : Verified hp e h rs r z → Bundle hp e h rs ts xs →
      Bundle hp e h rs (r::ts) (z::xs)

theorem Bundle.eval (hv : Bundle hp e h rs ts xs) (hr : SolveRows hp s rs) :
    (∀ a ∈ ts, ∃ P : parent s, Encodes P.val a.cls.as ∧
        parentScore h P = atElement s h (pick d a.cls.as)) ∧
      ts.map (fun a => atElement s h (pick d a.cls.as)) = xs := by
  induction hv with
  | nil => simp
  | @cons r z ts xs hb _ ih =>
    obtain ⟨P,hP,he⟩ := hb s hr
    have hu : atElement s h (pick d r.cls.as) = parentScore h P := by
      rw [pick_eq hP,at_val]
    refine ⟨?_,by rw [List.map_cons,hu,he,ih.2]⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨P,hP,hu.symm⟩
    · exact ih.1 a ha

theorem Verified.quick {L : List Charts.Chart} (R : Ticket)
    (hp : GoodPlaces d n ps) (ht : R.ready d e t n ps rs = true)
    (hc : Charts.complete t h L = true) (hm : 0 < h*n)
    (hz : R.quick d e h n ps rs L = k) : Verified hp e h rs R k := by
  intro s hr
  obtain ⟨P,hP,he⟩ := R.value_eq hp hr ht hc
  refine ⟨P,hP,he.trans ?_⟩
  simpa only [Ticket.value,Ticket.quick,quick_eq hm] using hz

theorem Certificate.certified (C : Certificate n t) (hp : GoodPlaces d n ps) (hd : d ≤ 6)
    (hg : C.groupOk d e ps = true) (hv : Bundle hp e h C.rows C.tickets xs)
    (hw : C.weigh d xs = k) : Result hp e h [C.rows] k := by
  simp only [Certificate.groupOk,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hg,hwit⟩,ht⟩,hn⟩ := hg
  refine ⟨by simpa using hg,?_⟩
  rw [List.map_singleton,List.sum_singleton,contribution,dite_eq_left hg]
  have hr := family_rows hp hg
  obtain ⟨hm,hx⟩ := hv.eval hr
  rw [classes_total h (generators_ok hp hr ht) C.tickets Ticket.cls _ hm hn
    (C.sample.bound hp hd hr hwit),← hw,← hx,Certificate.weigh,Certificate.zip_sum]
  rfl

#print axioms Certificate.certified

end Gruppen2048.Binary.Third.Small
