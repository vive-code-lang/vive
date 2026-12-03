-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Replay
import Vive.Compiler.Correspondence.Lexical.Signed

/-! Evaluate the lexical tree with symbolic inputs. A successful derivation
    determines the value or refusal for every concrete input that takes
    the supplied path. The source evaluation can discard a subtree on
    a known short-circuit edge. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

def Scope.eval (v : Inputs) (vars : Scope Term) : Scope := vars.mapValues (Term.eval v)

def selectValue (f : Facts) (p : Test) (yes no : Term) :
    {t : Term // Fact f fun v => t.eval v = if p.holds v then yes.eval v else no.eval v} :=
  match f.decide? p with
  | some ⟨true,h⟩ => ⟨yes,fun v hv => by simp [h v hv]⟩
  | some ⟨false,h⟩ => ⟨no,fun v hv => by simp [h v hv]⟩
  | none => ⟨.choose p yes no,fun _ _ => Term.eval_choose ..⟩

private def compare (f : Facts) (signed : Bool) (r : WordRelation) (x y : Term) :
    Symbolic f fun v => some (comparison signed r (x.eval v) (y.eval v)) :=
  let val := selectValue f (.ofRelation signed r x y) (.lit 1) (.lit 0)
  ⟨some val.val, fun v hv => by simp [val.property v hv,Term.eval,Test.compares]⟩

def truth? (f : Facts) (t : Term) : Option (Decision f fun v => t.eval v = 1) := do
  let d ← f.decide? ⟨.equal,t,.lit 1⟩
  return d.iff fun _ => by simp [Test.holds,Term.eval,WordRelation.holds,←UInt64.toNat_inj]

private theorem negate (x : UInt64) (small : x.toNat ≤ 1) :
    Bin.xor.eval x 1 = if x = 1 then 0 else 1 := by
  have h : x = 0 ∨ x = 1 := by simp only [←UInt64.toNat_inj,UInt64.reduceToNat]; omega
  rcases h with rfl|rfl <;> decide

private def selectBool (f : Facts) (cond x y : Term) :
    {t : Term // Fact f fun v => t.eval v = if cond.eval v = 1 then x.eval v else y.eval v} :=
  let b := Limits.infer f cond
  if h : x = .lit 0 ∧ y = .lit 1 ∧ b.hi ≤ 1 then
    ⟨.binary .xor cond (.lit 1),fun v hv => by
      have small := Nat.le_trans (b.valid hv).2 h.2.2
      simp [Term.eval,h.1,h.2.1,negate _ small]⟩
  else ⟨.choose ⟨.equal,cond,.lit 1⟩ x y,fun _ _ => by
    simp [Term.eval_choose,Test.holds,WordRelation.holds,Term.eval,←UInt64.toNat_inj]⟩

abbrev ExpressionView := Shown (optional Term.eval)

private def choose? {y n : Inputs → Computation (Option UInt64)} (f : Facts) (test : Term)
    (yes : Unit → Option (ExpressionView f y rs)) (no : Unit → Option (ExpressionView f n rs)) :
    Option (ExpressionView f (fun v => if test.eval v = 1 then y v else n v) rs) := do
  match truth? f test with
  | some ⟨true,h⟩ =>
    let ⟨w,hw⟩ ← yes ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | some ⟨false,h⟩ =>
    let ⟨w,hw⟩ ← no ()
    return ⟨w,fun v hv => by simp [h v hv,hw v hv]⟩
  | none =>
    match ← yes (), ← no () with
    | ⟨.done none a,hy⟩, ⟨.done none b,hn⟩ =>
      if eq : a = b then
        return ⟨.done none b,fun v hv => by by_cases h : test.eval v = 1 <;> simp [h,hy v hv,hn v hv,eq]⟩
      none
    | ⟨.done (some a) left,hy⟩, ⟨.done (some b) right,hn⟩ =>
      if eq : left = right then
        let val := selectBool f test a b
        return ⟨.done (some val.val) right,fun v hv => by
          by_cases h : test.eval v = 1 <;> simp [h,hy v hv,hn v hv,eq,View.map,val.property v hv]⟩
      none
    | _, _ => none

mutual

def Scalar.symbolic (f : Facts) (vars : Scope Term) (rs : Replies) :
    (e : Scalar) → Option (ExpressionView f (fun v => e.eval (vars.eval v)) rs)
  | .lit w => some (.word ⟨some (.lit w),fun _ _ => rfl⟩)
  | .var name =>
    some (.word ⟨vars.lookup name,fun _ _ => Scope.lookup_map _ vars name⟩)
  | .restrict d arg =>
    Shown.thenSome? (k := fun _ w => .done (if d.contains w then some w else none)) (arg.symbolic f vars rs)
      fun t _ => (restrict? f d t).map Shown.word
  | .binary op a b signed =>
    Shown.thenSome? (k := fun v x => (b.eval (vars.eval v)).thenSome fun y => .done (operation signed op x y))
      (a.symbolic f vars rs) fun x rest =>
      Shown.thenSome? (k := fun v y => .done (operation signed op (x.eval v) y)) (b.symbolic f vars rest)
        fun y _ => (operation? f signed op x y).map Shown.word
  | .compare r a b signed =>
    Shown.thenSome? (k := fun v x => (b.eval (vars.eval v)).thenSome fun y => .done (some (comparison signed r x y)))
      (a.symbolic f vars rs) fun x rest =>
      Shown.thenSome? (k := fun v y => .done (some (comparison signed r (x.eval v) y))) (b.symbolic f vars rest)
        fun y _ => some (.word (Lexical.compare f signed r x y))
  | .choose test a b =>
    Shown.thenSome? (k := fun v x => if x = 1 then a.eval (vars.eval v) else b.eval (vars.eval v))
      (test.symbolic f vars rs) fun t rest => choose? f t (fun _ => a.symbolic f vars rest) (fun _ => b.symbolic f vars rest)
  | .invoke n args =>
    Shown.thenSome? (k := fun _ xs => .ask n xs .done)
      (Scalar.symbols f vars rs args) fun xs rest => some (.ask n xs rest)

def Scalar.symbols (f : Facts) (vars : Scope Term) (rs : Replies) :
    (args : List Scalar) →
    Option (Shown (optional (many Term.eval)) f (fun v => Scalar.operands (vars.eval v) args) rs)
  | [] => some (.finish (some []) fun _ _ => rfl)
  | a :: args =>
    Shown.thenSome? (k := fun v x => (Scalar.operands (vars.eval v) args).thenSome fun xs => .done (some (x::xs)))
      (a.symbolic f vars rs) fun x rest =>
      Shown.thenSome? (k := fun v xs => .done (some (x.eval v :: xs))) (Scalar.symbols f vars rest args)
        fun xs _ => some (.finish (some (x::xs)) fun _ _ => rfl)

end

end Vive.Compiler.Correspondence.Lexical
