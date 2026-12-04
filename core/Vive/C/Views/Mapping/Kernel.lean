-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Resolve

/-! Evaluate the selected scalar expressions, guarded stores and
    worker calls. Each invocation keeps the actual label cost,
    including sent arguments and returned pointer writes. -/
namespace Vive.C.Views.Mapping
open Scalar (Place Expr)

def handled (g : Guarded) (vars : Vars) (s : Slots) : Option (Bool × Slots) := do
  if ← test (lookup vars s) g.condition then return (false,s)
  return (true,← compute vars s g.dst g.expr)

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
  | .fixed loop next => (loop.apply vars slots).bind (next.apply vars)
  | .guard_ g yes no => match handled g vars slots with
    | none => .invalid
    | some (true,s) => (yes.apply vars s).next
    | some (false,s) => (no.apply vars s).next
  | .call target body yes no => match target.load vars slots with
    | none => .invalid
    | some args =>
      let reply := body.apply target.worker.vars args
      (reply.bind fun (ok,child) =>
        let caller := target.restore slots child
        if ok then yes.apply vars caller else no.apply vars caller).next

def Kernel.worker (k : Kernel find) := k.callee.worker

def arguments (sample : UInt64) : Option UInt64 → Slots
  | none => #[some (.word sample)]
  | some x => #[some (.word sample),some (.word x)]

def Kernel.invoke (k : Kernel find) (x : UInt64) (cap : Option UInt64) :=
  k.code.apply k.worker.vars (initial k.worker (arguments x cap) #[]).slots

end Vive.C.Views.Mapping
