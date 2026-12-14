-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Frame

/-! A varying selection produces a word expression. Only branches
    that change the next instruction need a fixed comparison result. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

private theorem number (s : Run α) (a : Number Term) : Term.eval s (Formula.get a) = (values s).number a := by
  cases a <;> rfl

def calc_ (t : Phase) (f : IR.Bin) (a b : Number Term) : Calculation (env (α:=α) t) f a b :=
  ⟨.ref (Formula.binary f (Formula.get a) (Formula.get b)),fun x => by
    change f.eval _ _ = Formula.evalWith _ _ _
    rw [Formula.evalWith_binary]; cases a <;> cases b <;> rfl⟩

private def choice (f : IR.Cmp) (a b y n : Number Term) :=
  {term : Term // ∀ s : Run α,
    (if f.eval ((values s).number a) ((values s).number b)
        then (values s).number y else (values s).number n) = Term.eval s term}

private def choose? (f : IR.Cmp) (a b y n : Number Term) : Option (choice (α:=α) f a b y n) :=
  if h : f=.lt ∧ y=a ∧ n=b then
    some ⟨.invoke .min (Formula.get a) (Formula.get b),fun s => by
      obtain ⟨rfl,rfl,rfl⟩ := h;rw [←number s y,←number s n];rfl⟩
  else if h : f=.lt ∧ y=b ∧ n=a then
    some ⟨.invoke .max (Formula.get a) (Formula.get b),fun s => by
      obtain ⟨rfl,rfl,rfl⟩ := h;rw [←number s y,←number s n];rfl⟩
  else if h : f=.eq ∧ b=.lit 0 ∧ n=a then
    some ⟨.invoke .end_ (Formula.get a) (Formula.get y),fun s => by
      obtain ⟨rfl,rfl,rfl⟩ := h;rw [←number s y,←number s n];rfl⟩
  else none

def selection (t : Phase) (op : IR.Cmp) (i : Nat) (l r yes no : Arg) (s : Frame) (m : Nat) :
    Option (Adapter.Effect (env (α:=α) t) (.select op i l r yes no) s m) := do
  let ⟨a,h⟩ ← Reader.number s l
  let ⟨b,g⟩ ← Reader.number s r
  let ⟨y,on⟩ ← Reader.number s yes
  let ⟨n,off⟩ ← Reader.number s no
  let ⟨term,ok⟩ ← choose? (α:=α) op a b y n
  return ⟨true,s.set! i (.word (.ref term)),m,fun x => by
    let e := values x.val
    have val : (if op.eval (e.number a) (e.number b) then e.number y else e.number n) =
        e.number (.ref term) := ok x.val
    have got : readArg (e.slots s) (if op.eval (e.number a) (e.number b) then yes else no) =
        .ok (e.number (.ref term)) := by
      rw [←val];split
      · exact e.arg on
      · exact e.arg off
    change runOp _ (e.slots s) _ _ = _
    simp only [runOp,e.arg h,e.arg g,got,Env.put,Env.value,bind,Except.bind,pure,Except.pure];rfl⟩

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
