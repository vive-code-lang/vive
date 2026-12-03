-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CallPlan

/-! Estimate the slots and instructions charged to an expanded frame.
    A direct call charges its callee once for each occurrence. -/
namespace Vive.Surface.Export
open Source

structure Estimate where
  slots : Nat := 0
  lines : Nat := 0
  deriving DecidableEq

def Estimate.fits (e : Estimate) := e.slots ≤ CallPlan.frameSlots && e.lines ≤ CallPlan.instructions

def formals (d : Declaration) (entry : Bool) :=
  let args := d.procedure.get!.frame.formals
  if entry then args.length else (args.filter (·.byValue)).length

@[inline] def Estimate.line (e : Estimate) (costs : Std.HashMap String Estimate) (words : List String) :=
  match (Source.statement words).2 with
  | "locals" :: xs => {e with slots := e.slots + (xs.filter (· != "-")).length}
  | "call" :: callee :: _ =>
    match costs[callee]? with
    | some c => {slots := e.slots+c.slots, lines := e.lines+c.lines}
    | none => e
  | _ => e

def estimate (d : Declaration) (entry : Bool) (costs : Std.HashMap String Estimate) :=
  let initial := Estimate.mk (formals d entry) d.body.size
  d.body.foldl (fun current ln => current.line costs ln.words) initial

def consider (decls : Std.HashMap String Declaration) (root : String) (costs : Std.HashMap String Estimate) (n : String) :=
  let e := estimate (decls.get! n) (n == root) costs
  if e.fits then some (costs.insert n e) else none

def estimates (decls : Std.HashMap String Declaration) (root : String) (order : Array String) :=
  order.foldlM (consider decls root) {}

end Vive.Surface.Export
