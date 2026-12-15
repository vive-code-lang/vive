-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
import Vive.Compiler.Options

namespace Vive.Compiler.Rendered
open Core

/-- The inputs to one call of the pure exporter inside an export group.
    The symbol group controls sharing of prepared tables. -/
structure Request where
  symbol : String
  symbols : List String := [symbol]
  placement : Vive.C.Placement := .external
  options : Vive.Compiler.ExportOptions := {}
  policy : Loops.PolicyFile := {}
  binding : Option Native.BorrowedABI.Projection := none
  withInterface : Bool := false

def Request.emit (r : Request) (p : Checked) (root : String) : Result Vive.C.Export := do
  let o := r.options
  let emit ← Vive.Compiler.exporter p r.symbols o.trusted o.valueRoots r.policy o.optimizer
    o.workspaceRoots (fun _ => pure (r.binding,o.cBinding)) r.withInterface
  emit root r.symbol r.placement

def Request.embedded (r : Request) : Bool :=
  match r.placement with
  | .embedded _ => true
  | .external => false

def Request.prepare (r : Request) (graph : Checked) (root : String) : Result Native.Callable :=
  let o := r.options
  Native.prepareCallable graph root r.symbol r.embedded (o.valueRoots.contains r.symbol)
    r.policy o.optimizer (o.workspaceRoots.contains r.symbol) r.binding o.cBinding

def Request.abi (r : Request) : Vive.HostView.ABI :=
  if r.binding.isSome then .callbacks else .direct r.options.cBinding

def Request.namePrefix (r : Request) :=
  callablePrefix r.symbol r.embedded (r.options.valueRoots.contains r.symbol)

def Request.lower (r : Request) (graph : Checked) (name : String) (proc : CheckedProc) : Result Native.Lowering :=
  let copied := r.binding.isNone && proc.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  Native.Lowering.prepare graph name r.namePrefix copied (boundary := .host)
    (policy := r.policy) (options := r.options.optimizer) (viewABI := r.abi) (layoutFor := Native.Layout.callable r.embedded)

end Vive.Compiler.Rendered
