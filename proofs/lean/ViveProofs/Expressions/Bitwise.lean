-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Extension

/-! The count check may be omitted for a small literal. A checked left
    shift also tests the operand against the largest word shifted right
    by the count, before publishing its result. -/
namespace ViveProofs.Expressions
open Vive.Core Vive.Compiler.Correspondence
open Arithmetic (Holds)
open Expression (State)

private def add (s : State) (op : Action) : State := {s with actions := s.actions.push op}
private def fresh (s : State) := Symbol.value (s.actions.size + 1) 0

private def small : Symbol → Bool
  | .word count => count < 64
  | _ => false

private def counted (s : State) (b : Symbol) :=
  if small b then s else add s (.test .le b (.word 63))

private theorem small_sound (h : small b) (r : Holds env b y) : y.toNat < 64 := by
  cases b <;> simp [small] at h
  simp [Holds, Symbol.get] at r
  subst y
  simpa only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] using h

private theorem count_bound (y : UInt64) : IR.Cmp.le.eval y 63 ↔ y.toNat < 64 := by
  simp only [IR.Cmp.eval, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  omega

private theorem count (h : Computes (counted s b) st sym a b f) :
    Computes s st sym a b (fun x y => if y.toNat < 64 then f x y else none) := by
  by_cases lit : small b
  · simp only [counted, lit, ↓reduceIte] at h
    obtain ⟨ops, emits, sim⟩ := h
    refine ⟨ops, emits, ?_⟩
    intro env x y size l r
    simp only [if_pos (small_sound lit r)]
    exact sim size l r
  · simp only [counted, lit, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ops, emits, sim⟩ := h
    refine ⟨.test .le b (.word 63) :: ops, ⟨emits.vars, ?_, emits.pure⟩, ?_⟩
    · simpa [add] using emits.actionsEq
    intro env x y size l r p policy answer rest m ok out final run
    have check := Arithmetic.test r (v := 63) (by rfl) run
    simp only [count_bound] at check
    by_cases bound : y.toNat < 64
    · simp only [bound, ↓reduceIte] at check ⊢
      have tail := sim (by simp [size, add]) (l.push _) (r.push _) check
      cases e : f x y with
      | none => simpa only [e] using tail
      | some z =>
        simp only [e] at tail
        obtain ⟨end_, adv, val, rest⟩ := tail
        exact ⟨end_, ⟨adv.size, fun old => adv.holds (old.push _)⟩, val, rest⟩
    · simp only [bound, ↓reduceIte] at check ⊢
      exact check

private abbrev top := UInt64.ofNat (2^64-1)

private def shifted (s : State) (b : Symbol) : State × Symbol :=
  match b with
  | .word n => (s,.word (IR.Bin.shr.eval top n))
  | _ => (add s (.binary .shr (.word top) b), fresh s)

private def limited (s : State) (a b : Symbol) :=
  add (shifted s b).1 (.test .le a (shifted s b).2)

private theorem limit (s : State) (a b : Symbol) :
    Computes s (add (limited s a b) (.binary .shl a b)) (fresh (limited s a b)) a b
      (fun x y => if IR.Cmp.le.eval x (IR.Bin.shr.eval top y) then some (IR.Bin.shl.eval x y) else none) := by
  let start := match b with | .word _ => [] | _ => [Action.binary .shr (.word top) b]
  let actions := [Action.test .le a (shifted s b).2, .binary .shl a b]
  refine ⟨start ++ actions, ?_, ?_⟩
  · cases b <;> exact ⟨rfl, by simp [start,actions,limited,shifted,add], rfl⟩
  intro env x y size l r p policy answer rest m ok out final run
  obtain ⟨mid,adv,bound,high⟩ : ∃ mid, Advances env mid (shifted s b).1 ∧
      Holds mid (shifted s b).2 (IR.Bin.shr.eval top y) ∧
      Evaluation p policy answer (actions ++ rest) mid m ok out final := by
    cases b with
    | vacant => cases r
    | word n =>
      have : n = y := by simpa [Holds,Symbol.get] using r
      subst n
      exact ⟨_,⟨size,fun h => h⟩,rfl,run⟩
    | value =>
      have step := Arithmetic.binary (u := top) (by rfl) r run
      refine ⟨_,⟨by simp [shifted,add,size],fun h => h.push _⟩,?_,step⟩
      simpa [shifted,fresh,size] using Arithmetic.fresh env (IR.Bin.shr.eval top y)
  have check := Arithmetic.test (adv.holds l) bound high
  by_cases fits : IR.Cmp.le.eval x (IR.Bin.shr.eval top y)
  · simp only [fits, ↓reduceIte] at check ⊢
    have tail := Arithmetic.binary ((adv.holds l).push _) ((adv.holds r).push _) check
    refine ⟨_, ⟨by simp [limited,add,adv.size], fun h => ((adv.holds h).push _).push _⟩, ?_, tail⟩
    simpa [fresh,limited,add,adv.size] using Arithmetic.fresh (mid.push #[]) (IR.Bin.shl.eval x y)
  · simp only [fits, Bool.false_eq_true, ↓reduceIte] at check ⊢
    exact check

private theorem shr (x y : UInt64) :
    UInt64.ofNat (x.toNat / 2^(y.toNat % 64)) = IR.Bin.shr.eval x y := by
  rw [←(Arithmetic.shifts x y).1, UInt64.ofNat_toNat]

private theorem shl (x y : UInt64) :
    UInt64.ofNat (x.toNat * 2^(y.toNat % 64)) = IR.Bin.shl.eval x y := by
  apply UInt64.toNat_inj.mp
  exact (Arithmetic.shifts x y).2.symm

private theorem checkedLeft :
    shiftLeft false = fun x y => if y.toNat < 64 then
      (if IR.Cmp.le.eval x (IR.Bin.shr.eval top y) then some (IR.Bin.shl.eval x y) else none)
    else none := by
  funext x y
  simp only [shiftLeft, Bool.false_eq_true, ↓reduceIte, ← Arithmetic.shift_guard, Bool.and_eq_true, count_bound]
  by_cases pass : y.toNat < 64
  · simp [pass, ←shl, Nat.mod_eq_of_lt pass]
  · simp [pass]

private theorem checkedRight :
    shiftRight false = fun x y => if y.toNat < 64 then some (IR.Bin.shr.eval x y) else none := by
  funext x y
  by_cases pass : y.toNat < 64
  · simp [shiftRight, pass, ←shr, Nat.mod_eq_of_lt pass]
  · simp [shiftRight, pass]

private theorem runLeft (s : State) (a b : Symbol) :
    (Expression.binary false "<<" a b).run s =
      .ok (fresh (limited (counted s b) a b), add (limited (counted s b) a b) (.binary .shl a b)) := by
  cases b <;> try rfl
  rename_i n
  by_cases h : n < 64 <;> simp only [Expression.binary, counted, small, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl


private theorem runRight (s : State) (a b : Symbol) :
    (Expression.binary false ">>" a b).run s =
      .ok (fresh (counted s b), add (counted s b) (.binary .shr a b)) := by
  cases b <;> try rfl
  rename_i n
  by_cases h : n < 64 <;> simp only [Expression.binary, counted, small, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem wrappingLeft : shiftLeft true = fun x y => some (IR.Bin.shl.eval x y) := by
  funext x y
  simp only [shiftLeft, ↓reduceIte, shl]

private theorem wrappingRight : shiftRight true = fun x y => some (IR.Bin.shr.eval x y) := by
  funext x y
  simp [shiftRight, shr]

private theorem wrapped_shift (op : IR.Bin)
    (h : (Expression.wrappedShift op a b >>= pure).run s = .ok (sym,st)) :
    Computes s st sym a b (fun x y => some (op.eval x y)) := by
  cases a <;> cases b <;> cases h <;> try exact binary_computes op s _ _
  refine ⟨[], ⟨rfl, by simp, rfl⟩, ?_⟩
  intro env x y size l r p policy answer rest m ok out final run
  simp [Holds, Symbol.get] at l r
  subst x
  subst y
  exact ⟨env,⟨size,fun h => h⟩,rfl,run⟩

/-- The emitted bitwise instructions implement the surface result for
    both shift modes. A rejected count or lost high bit stops the suffix. -/
theorem bitwise (token : String) (mem : token ∈ ["&", "|", "^", "<<", "<<%", ">>", ">>%"])
    (accepted : (Expression.binary wrap token a b).run s = .ok (sym,st)) :
    Computes s st sym a b (applyWord token wrap) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases wrap <;> cases accepted <;> exact binary_computes .band s a b
  · cases wrap <;> cases accepted <;> exact binary_computes .bor s a b
  · cases wrap <;> cases accepted <;> exact binary_computes .xor s a b
  · change Computes s st sym a b (shiftLeft wrap)
    cases wrap
    · rw [runLeft] at accepted
      cases accepted
      rw [checkedLeft]
      exact count (limit (counted s b) a b)
    · rw [wrappingLeft]
      exact wrapped_shift .shl accepted
  · change Computes s st sym a b (shiftLeft true)
    rw [wrappingLeft]
    cases wrap <;> exact wrapped_shift .shl accepted
  · change Computes s st sym a b (shiftRight wrap)
    cases wrap
    · rw [runRight] at accepted
      cases accepted
      rw [checkedRight]
      exact count (binary_computes .shr (counted s b) a b)
    · rw [wrappingRight]
      exact wrapped_shift .shr accepted
  · change Computes s st sym a b (shiftRight true)
    rw [wrappingRight]
    cases wrap <;> exact wrapped_shift .shr accepted

end ViveProofs.Expressions
