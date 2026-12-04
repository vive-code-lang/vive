-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Dispatch

/-! A scalar map kernel is a closed acyclic worker. Read its
    control flow from the selected function. Every invocation
    evaluates the actual scalar expressions and determines its
    own instruction count and status. -/
namespace Vive.C.Views.Mapping
open Scalar (Expr Place)

structure Timed (α : Type) where
  steps : Nat
  result : Option α

def Timed.next (t : Timed α) := {t with steps := t.steps+1}

def Timed.invalid : Timed α := ⟨1,none⟩

inductive Tree where
  | ret (ok : Bool)
  | jump (next : Tree)
  | assign (dst : Place) (e : Expr) (next : Tree)
  | branch (e : Expr) (yes no : Tree)
  deriving DecidableEq

inductive Fits (w : Worker) : String → Tree → Prop where
  | ret (fetch : w.fetch l = some (.ret ok)) : Fits w l (.ret ok)
  | jump (fetch : w.fetch l = some (.jump k)) (tail : Fits w k next) : Fits w l (.jump next)
  | assign (fetch : w.fetch l = some (.assign p e k)) (tail : Fits w k next) : Fits w l (.assign p e next)
  | branch (fetch : w.fetch l = some (.branch e y n)) (left : Fits w y a) (right : Fits w n b) : Fits w l (.branch e a b)

def readTree (w : Worker) (l : String) : Nat → Option {tree // Fits w l tree}
  | 0 => none
  | n+1 => match h : w.fetch l with
    | some (.ret _) => some ⟨_,.ret h⟩
    | some (.jump k) => do
      let body ← readTree w k n
      return ⟨_,.jump h body.property⟩
    | some (.assign _ _ k) => do
      let body ← readTree w k n
      return ⟨_,.assign h body.property⟩
    | some (.branch _ x y) => do
      let a ← readTree w x n
      let b ← readTree w y n
      return ⟨_,.branch h a.property b.property⟩
    | _ => none

def compute (vars : Vars) (s : Slots) (target : Place) (e : Expr) :=
  (value (lookup vars s) e).bind (putWord vars s target)

def Tree.apply (tree : Tree) (vars : Vars) (slots : Slots) : Timed (Bool × Slots) :=
  match tree with
  | .ret ok => ⟨1,some (ok,slots)⟩
  | .jump next => (next.apply vars slots).next
  | .assign p e next => match compute vars slots p e with
    | none => .invalid
    | some updated => (next.apply vars updated).next
  | .branch e yes no => match test (lookup vars slots) e with
    | none => .invalid
    | some true => (yes.apply vars slots).next
    | some false => (no.apply vars slots).next

structure Kernel where
  callee : Callable
  code : Tree
  plain : callee.forward = none
  route : Fits callee.worker callee.worker.entry code

def Kernel.read (f : Callable) : Option {k : Kernel // k.callee = f} := do
  if direct : f.forward.isNone then
    let w := f.worker
    let code ← readTree w w.entry w.blocks.length
    return ⟨⟨f,code.val,Option.isNone_iff_eq_none.mp direct,code.property⟩,rfl⟩
  none

def Kernel.worker (k : Kernel) := k.callee.worker

def arguments (sample : UInt64) : Option UInt64 → Slots
  | none => #[some (.word sample)]
  | some x => #[some (.word sample),some (.word x)]

def Kernel.invoke (k : Kernel) (x : UInt64) (cap : Option UInt64) :=
  k.code.apply k.worker.vars (initial k.worker (arguments x cap) #[]).slots

end Vive.C.Views.Mapping
