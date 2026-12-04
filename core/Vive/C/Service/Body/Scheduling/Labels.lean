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

def complete (op : Last) (blocked : Bool) : Status → Turn
  | .active a => .move (boot a)
  | .returned code seen w => .move (.done code seen,w)
  | .waiting a => if blocked then .still else .move (.blocked a.toThread op,a.world)

def request (defs : Definitions) (a : Active) (op : Last) (blocked : Bool) : Effect (Option Turn) :=
  (transfer defs a op).map (Option.map (complete op blocked))

def active (defs : Definitions) (started : Bool) (a : Active) : Effect (Option Turn) :=
  match a.toThread.fetch with
  | none => .fixed none
  | some block =>
    match block.before.foldlM Prefix.run a with
    | none => .fixed none
    | some next =>
      match freeze next block.last with
      | none => .fixed none
      | some (.fork s) => .fixed ((launch next s started).map Turn.move)
      | some op => request defs next op false

end Vive.C.Service.Body.Scheduling
