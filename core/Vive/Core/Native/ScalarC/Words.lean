-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Layout
import Vive.Core.StoredWordPlan

/-! The allowed C expressions for computations on unsigned words. -/

namespace Vive.Core.Native.ScalarC.Workers
open Vive.C.Scalar

abbrev WordArg (w : Worker) (a : Arg) := ArgType w IntDomain.word.rep a

def masked (x : Expr) := Expr.binary .band x (.literal .int 63)

def wordBinary (f : Bin) (x y : Expr) : Option Expr :=
  match f with
  | .add => some (.binary .add x y)
  | .sub => some (.binary .sub x y)
  | .mul => some (.binary .mul x y)
  | .band => some (.binary .band x y)
  | .bor => some (.binary .bor x y)
  | .xor => some (.binary .xor x y)
  | .shl => some (.binary .shl x (masked y))
  | .shr => some (.binary .shr x (masked y))
  | .order => some (.binary .add (.binary .ge x y) (.binary .gt x y))
  | _ => none

def compare (f : Cmp) (x y : Expr) : Expr :=
  .binary (match f with | .eq => .eq | .lt => .lt | .le => .le) x y

def selection (cmp : Cmp) (x y t f : Arg) (l r yes no : Expr) : Expr :=
  if StoredWord.selectsMin cmp x y t f then .wordExtreme false l r
  else if StoredWord.selectsMin cmp x y f t then .wordExtreme true l r
  else .wordSelect (compare cmp l r) yes no

inductive Formula where
  | word (arg : Arg)
  | zeros (side : BitEnd) (x : Arg)
  | binary (f : Bin) (a b : Arg)
  | select (f : Cmp) (x y t n : Arg)

def Formula.source (dst : Nat) : Formula → Op
  | .word x => .set dst x
  | .zeros side x => .countZeros side dst x
  | .binary f a b => .bin f dst a b
  | .select cmp x y t n => .select cmp dst x y t n

def Formula.args : Formula → List Arg
  | .word x | .zeros _ x => [x]
  | .binary _ a b => [a,b]
  | .select _ x y t n => [x,y,t,n]

def Formula.target (w : Worker) : Formula → Option Expr
  | .word x => (layout w).arg x
  | .zeros side (.lit n) => some (.literal .u64 (side.count n).toNat)
  | .zeros side (.reg i) => ((layout w).arg (.reg i)).map (.wordCount (.full side))
  | .binary f a b => do wordBinary f (← (layout w).arg a) (← (layout w).arg b)
  | .select cmp x y t n => do
    return selection cmp x y t n (← (layout w).arg x) (← (layout w).arg y) (← (layout w).arg t) (← (layout w).arg n)

abbrev Formula.typed (w : Worker) (f : Formula) := ∀ arg ∈ f.args, WordArg w arg

def assignment (dst : Variable) (x : Expr) (yes : Nat) : Block :=
  .transfer ⟨[],[.assign (.outer dst.place) x],C.label yes⟩

def branching (cmp : Cmp) (x y : Expr) (yes no : Nat) : Block :=
  .transfer ⟨[],[.branch (compare cmp x y) (C.label yes)],C.label no⟩

inductive WordRule (w : Worker) (pcs : List Nat) : Instr → Block → Prop where
  | assign {formula : Formula} (typed : formula.typed w) (target : formula.target w = some expr)
      (var : binding w dst = some out) (ty : out.ty = .u64) (next : yes ∈ pcs) :
      WordRule w pcs (.step (Formula.source dst formula) yes no) (assignment out expr yes)
  | branch (lhs : WordArg w x) (rhs : WordArg w y)
      (left : (layout w).arg x = some l) (right : (layout w).arg y = some r)
      (first : yes ∈ pcs) (second : no ∈ pcs) :
      WordRule w pcs (.step (.cmp cmp x y) yes no) (branching cmp l r yes no)

private def checkAssign (w : Worker) (pcs : List Nat) (dst : Nat) (form : Formula)
    (b : Block) (yes no : Nat) : Option (PLift (WordRule w pcs (.step (form.source dst) yes no) b)) :=
  match target : form.target w, var : binding w dst with
  | some expr,some out =>
    if h : form.typed w ∧ out.ty = .u64 ∧ yes ∈ pcs ∧ assignment out expr yes = b then
      some ⟨h.2.2.2 ▸ WordRule.assign h.1 target var h.2.1 h.2.2.1⟩
    else none
  | _,_ => none

def checkWord (w : Worker) (pcs : List Nat) (i : Instr) (b : Block) : Option (PLift (WordRule w pcs i b)) :=
  match i with
  | .step (.set dst x) yes no => checkAssign w pcs dst (.word x) b yes no
  | .step (.countZeros side dst x) yes no => checkAssign w pcs dst (.zeros side x) b yes no
  | .step (.bin f dst x y) yes no => checkAssign w pcs dst (.binary f x y) b yes no
  | .step (.select f dst x y t n) yes no => checkAssign w pcs dst (.select f x y t n) b yes no
  | .step (.cmp f x y) yes no =>
    match l : (layout w).arg x, r : (layout w).arg y with
    | some a,some c =>
      if h : WordArg w x ∧ WordArg w y ∧ yes ∈ pcs ∧ no ∈ pcs ∧ branching f a c yes no = b then
        some ⟨h.2.2.2.2 ▸ WordRule.branch h.1 h.2.1 l r h.2.2.1 h.2.2.2.1⟩
      else none
    | _,_ => none
  | _ => none

end Vive.Core.Native.ScalarC.Workers
