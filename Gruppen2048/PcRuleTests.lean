module

public import Gruppen2048.PcEquations

@[expose] public section

namespace Gruppen2048.PC.Tests

variable {rs : Code} {xs : List Sym} {q : Sym}

def extended (n bits : ℕ) (xs : List Sym) := values n bits xs ++ [2 ^ n]

theorem extended_images (l : List ℕ) (o n b : ℕ) :
    extended n b (simages l o) = Extension.putImages n l (b >>> o) :=
  simages_value l o n b

theorem square_test (hb : Bounded rs) (u b : ℕ)
    (hx : ∀ a ∈ xs, a.base < 2 ^ rs.length) (hxq : q.base < 2 ^ xs.length)
    {x : Sym} (hz : x.base < 2 ^ rs.length) (ps : Tests) :
    let f := smul rs u
    let g := mul (liftCode rs (b >>> u))
    let v := x.value rs.length b
    holds b ((f x x, seval f xs q) :: ps) ↔
      g v v = eval g (extended rs.length b xs) (q.value xs.length b) ∧ holds b ps := by
  dsimp only
  rw [cons (smul_lt hb _ _ _ hz hz) (seval_lt hb _ _ _ hx),
    smul_value hb _ _ _ _ hz hz, seval_value hb _ _ _ _ hx hxq]
  rfl

theorem rules_test (hb : Bounded rs) (u b : ℕ)
    (hx : ∀ a ∈ xs, a.base < 2 ^ rs.length) {ys : List Sym}
    (hy : ∀ a ∈ ys, a.base < 2 ^ xs.length) (hl : xs.length = ys.length)
    {x : Sym} (hz : x.base < 2 ^ rs.length) :
    let f := smul rs u
    let g := mul (liftCode rs (b >>> u))
    let v := x.value rs.length b
    holds b ((xs.map (f x)).zip (ys.map fun a => f (seval f xs a) x)) ↔
      (values rs.length b xs).map (g v) =
        (values xs.length b ys).map (fun a => g (eval g (extended rs.length b xs) a) v) := by
  dsimp only
  rw [zip (by simp only [List.length_map, hl]) (by
        rw [List.forall_mem_map]
        exact fun a ha => smul_lt hb _ _ _ hz (hx a ha)) (by
        rw [List.forall_mem_map]
        exact fun a _ => smul_lt hb _ _ _ (seval_lt hb _ _ _ hx) hz)]
  have he (a : Sym) (ha : a ∈ ys) :
      (smul rs u (seval (smul rs u) xs a) x).value rs.length b =
      mul (liftCode rs (b >>> u))
        (eval (mul (liftCode rs (b >>> u))) (extended rs.length b xs) (a.value xs.length b))
        (x.value rs.length b) := by
    rw [smul_value hb _ _ _ _ (seval_lt hb _ _ _ hx) hz, seval_value hb _ _ _ _ hx (hy a ha)]
    rfl
  rw [val_map (fun a ha => smul_value hb u b x a hz (hx a ha)), val_map he]
  simp only [values, List.map_map, Function.comp_def]

theorem action_test (hb : Bounded rs) (u b : ℕ)
    (hx : ∀ a ∈ xs, a.base < 2 ^ rs.length) (hl : xs.length = rs.length)
    (hq : q.base < 2 ^ rs.length) :
    let f := smul rs u
    let g := mul (liftCode rs (b >>> u))
    let v := q.value rs.length b
    holds b ((xs.map (fun a => f (seval f xs a) q)).zip
      ((List.range rs.length).map fun i => f q ⟨2^i,0⟩)) ↔
      (values rs.length b xs).map (fun a => g (eval g (extended rs.length b xs) a) v) =
        (List.range rs.length).map (fun i => g v (2^i)) := by
  dsimp only
  have hp (i : ℕ) (hi : i ∈ List.range rs.length) : (Sym.mk (2^i) 0).base < 2 ^ rs.length :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (List.mem_range.mp hi)
  rw [zip (by simp only [List.length_map, List.length_range, hl]) (by
        rw [List.forall_mem_map]
        exact fun a _ => smul_lt hb _ _ _ (seval_lt hb _ _ _ hx) hq) (by
        rw [List.forall_mem_map]
        exact fun i hi => smul_lt hb _ _ _ hq (hp i hi))]
  have he (a : Sym) (ha : a ∈ xs) :
      (smul rs u (seval (smul rs u) xs a) q).value rs.length b =
      mul (liftCode rs (b >>> u))
        (eval (mul (liftCode rs (b >>> u))) (extended rs.length b xs) (a.value rs.length b))
        (q.value rs.length b) := by
    rw [smul_value hb _ _ _ _ (seval_lt hb _ _ _ hx) hq, seval_value hb _ _ _ _ hx
      (by rw [hl]; exact hx a ha), hl]
    rfl
  rw [val_map he, val_map (fun i hi => smul_value hb u b q _ hq (hp i hi))]
  simp only [values, List.map_map, Function.comp_def]
  simp [Sym.value]

end Gruppen2048.PC.Tests
