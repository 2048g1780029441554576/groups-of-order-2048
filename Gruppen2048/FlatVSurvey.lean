module
public import Gruppen2048.FlatVSeed
public import Gruppen2048.FlatVMarked

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index} {m : ℕ} {p : Triple i.N}

def Active (i : Index) := i.old.val.testBit 0 = i.old.val.testBit 1
instance (i : Index) : Decidable (Active i) := by unfold Active;infer_instance

def QuietBook (i : Index) (m : ℕ) :=
  ∀ t : Tag, seed m t ≠ 0 → t.1.val%2 = 0

instance (i : Index) (m : ℕ) : Decidable (QuietBook i m) := by unfold QuietBook;infer_instance

theorem QuietBook.zero (b : QuietBook i m) (h : SeedCheck i m) {s : Step i.N}
    (hs : Normalized s.α) (hu : Mild s) (hq : s.q ∈ i.phi) : ¬ Marked s.α := by
  obtain ⟨t,he,ht⟩ := h.cover hs hu hq
  have hh := h t
  simp only [SeedTest,ht,↓reduceIte] at hh
  have ha := hh.2.2.2 (b t ht)
  rw [← he] at ha
  intro hn
  apply hn
  rw [map_pow]
  exact even_floor ha.1 ha.2

theorem Reduced.active (h : Reduced p) (e : SeedCheck i m) (q : ¬ Active i → QuietBook i m) :
    Active i := by
  by_contra hn
  have hz := q hn
  rcases h.mark with a|a|a
  · exact hz.zero e h.one h.r (h.phi _ (by simp [rows])) a
  · exact hz.zero e h.two h.s (h.phi _ (by simp [rows])) a
  exact hz.zero e h.three h.t (h.phi _ (by simp [rows])) a

def decodeTag (n : ℕ) : Tag :=
  (⟨n/32%8,by omega⟩,⟨n/4%8,by omega⟩,⟨n%4,by omega⟩)

structure ListOf where
  len : ℕ
  codes : ℕ
  addresses : ℕ

namespace ListOf
variable (a : ListOf)

def tagAt (n : Fin a.len) := decodeTag (a.codes >>> (8*n.val))
def which (t : Tag) := (a.addresses >>> (6*tid t)) % 64

def Check (m : ℕ) :=
  (∀ t : Tag, seed m t ≠ 0 → a.which t < a.len ∧ decodeTag (a.codes >>> (8*a.which t)) = t) ∧
  ∀ n : Fin a.len, seed m (a.tagAt n) ≠ 0 ∧ a.which (a.tagAt n) = n.val

instance (m : ℕ) : Decidable (a.Check m) := by
  unfold Check;infer_instance

theorem complete {a : ListOf} (e : SeedCheck i m) (c : a.Check m)
    {s : Step i.N} (hs : Normalized s.α) (hu : Mild s) (hq : s.q ∈ i.phi) :
    ∃ n : Fin a.len, view s.α = face i (a.tagAt n) := by
  obtain ⟨t,he,ht⟩ := e.cover hs hu hq
  obtain ⟨hn,h⟩ := c.1 _ ht
  exact ⟨⟨_,hn⟩,by rw [tagAt,h,he]⟩

end ListOf
end Gruppen2048.Flat.V
