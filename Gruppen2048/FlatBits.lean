module

public import Gruppen2048.PcSingleCert

/-! Eine Nummerierung dient lediglich als Zeuge. Auf allen verwendeten
Masken wird die Linksinverse geprüft. So genügt ein Bit pro Maske auch
für unsortierte oder mehrfach vorkommende Einträge. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC PC.Mark

def flags (key : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< key x) ||| flags key xs

theorem flag_iff (key : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (flags key xs).testBit n = true ↔ ∃ x ∈ xs, key x = n := by
  induction xs with
  | nil => simp [flags]
  | cons x xs ih =>
    simp only [flags,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    aesop

structure Index where
  key : ℕ → ℕ
  inv : ℕ → ℕ
  tag : ℕ → ℕ

namespace Index

def sane (c : Index) (x : ℕ) := c.inv (c.key x) == x
def rank (c : Index) (x : ℕ) := c.tag (c.key x)
def color (c : Index) (x : ℕ) := c.rank x &&& 127

variable {c : Index} {x : ℕ} {vs rs : List ℕ} {ts : LineTable}

theorem mem_flags (hs : c.sane x = true) (hv : vs.all c.sane = true) :
    (flags c.key vs).testBit (c.key x) = true ↔ x ∈ vs := by
  rw [flag_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    have := List.all_eq_true.mp hv _ hy
    simp only [sane,beq_iff_eq] at hs this
    rw [h,hs] at this
    exact this.symm ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

def rowOK (c : Index) (v : ℕ) (a : List (ℕ × ℕ)) :=
  flags c.key (a.map Prod.fst) == v && flags c.key (a.map Prod.snd) == v &&
  a.all fun p => c.sane p.1 && c.sane p.2 && c.color p.1 == c.color p.2

def lowers (c : Index) (a : List (ℕ × ℕ)) :=
  (a.filter fun p => decide (c.rank p.2 < c.rank p.1)).map Prod.fst

def down (c : Index) : LineTable → ℕ
  | [] => 0
  | a :: as => flags c.key (c.lowers a) ||| c.down as

def verify (c : Index) (vs : List ℕ) (ts : LineTable) (rs : List ℕ) : Bool :=
  let v := flags c.key vs
  vs.all c.sane && rs.all c.sane && ts.all (c.rowOK v) &&
    (flags c.key rs ||| c.down ts) == v && decide (rs.map c.color).Nodup

theorem mem_down (n : ℕ) :
    (c.down ts).testBit n = true ↔ ∃ a ∈ ts, (flags c.key (c.lowers a)).testBit n = true := by
  induction ts with
  | nil => simp [down]
  | cons a ts ih => simp [down,Nat.testBit_or,ih]

theorem rowOK_sound {a : List (ℕ × ℕ)} (hv : vs.all c.sane = true)
    (h : c.rowOK (flags c.key vs) a = true) :
    (∀ x ∈ vs, ∃ y ∈ vs, (x,y) ∈ a ∧ c.color x = c.color y) ∧
    (∀ p ∈ a, c.sane p.1 = true ∧ p.2 ∈ vs) := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have ha : (a.map Prod.fst).all c.sane = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (h.2 _ hp).1.1
  have hb (p : ℕ × ℕ) (hp : p ∈ a) : p.2 ∈ vs := by
    rw [← mem_flags (h.2 p hp).1.2 hv,← h.1.2,flag_iff]
    exact ⟨_,List.mem_map_of_mem hp,rfl⟩
  refine ⟨?_,fun p hp => ⟨(h.2 _ hp).1.1,hb p hp⟩⟩
  intro x hx
  have hs := List.all_eq_true.mp hv x hx
  have hm := (mem_flags hs hv).mpr hx
  rw [← h.1.1,mem_flags hs ha] at hm
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp hm
  exact ⟨v,hb _ hp,hp,(h.2 _ hp).2⟩

end Index
end Gruppen2048.Flat
