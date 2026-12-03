-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Landing

/-! A selected invocation with its expected memory index.
    The visible response can resume the same symbolic
    environment when earlier names keep their meanings. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter (Template World Reader)
variable {I W V : Type} {e : World I W V}

structure Visit (e : World I W V) (p : Checked) (q : CheckedProc) (pt : Point W V)
    (name : String) (args : Template W V) (after : Nat) where
  call : Call e p q pt name args
  memory_ : call.pre.final = after

def visit? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (pt : Point W V)
    (name : String) (args : Template W V) (after := 0) : Option (Visit e p q pt name args after) := do
  let c ← call? r q pt name args
  if eq : c.pre.final = after then return ⟨c,eq⟩
  none

def Visit.next (v : Visit e p q pt name a n) (tag : Bool) (out : Template W V) := v.call.resume tag v.call.pre.out out

end Vive.Core.Reference.Library.Transfer
