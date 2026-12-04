-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Launch

/-!
# One turn at a C label

The label evaluates its prefixes once. A waiting request retains its
arguments until the next attempt. The blocked send holds the word
passed to the runtime even if its source cell later changes.
-/
namespace Vive.C.Service.Body.Scheduling

open Vive.C.Service.Banks (Pair)
open Vive.C.Service.Banks.Calling (Start)

private def freeze (a : Active) : Last → Option Last
  | .test (.send true term) yes no => do
    let value ← eval a.frame a.world term
    return .test (.send true (.literal .u64 value.toNat)) yes no
  | op => some op

def complete (g : Granularity) (op : Last) (blocked : Bool) : Status → Turn
  | .active a => .move (bootAt g a)
  | .returned code seen w => .move (.done code seen,w)
  | .waiting a => if blocked then .still else .move (.blocked a.toThread op g,a.world)

def request (g : Granularity) (defs : Definitions) (a : Active) (op : Last) (blocked : Bool) : Effect (Option Turn) :=
  (transfer defs a op).map (Option.map (complete g op blocked))

private def last (g : Granularity) (defs : Definitions) (started : Bool) (a : Active) (op : Last) : Effect (Option Turn) :=
  match freeze a op with
  | none => .fixed none
  | some (.fork s) => .fixed ((launch a s started g).map Turn.move)
  | some k => request g defs a k false

/-- An effect turn performs one prefix or the final transfer. Each
    suspended prefix retains the exact suffix of its parsed C block. -/
def label (g : Granularity) (defs : Definitions) (started : Bool) (a : Active) (block : Block) : Effect (Option Turn) :=
  match g,block.before with
  | .effect,head::more =>
    let resume := fun next : Active => Turn.move (.part next.toThread {block with before := more},next.world)
    .fixed ((Prefix.run a head).map resume)
  | _,_ =>
    match block.before.foldlM Prefix.run a with
    | none => .fixed none
    | some next => last g defs started next block.last

def active (g : Granularity) (defs : Definitions) (started : Bool) (a : Active) : Effect (Option Turn) :=
  match a.toThread.fetch with
  | none => .fixed none
  | some b => label g defs started a b

end Vive.C.Service.Body.Scheduling
