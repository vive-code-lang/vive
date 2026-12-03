-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
import Vive.Compiler.Options
import Vive.Compiler.Rendered
import Vive.Core.Native.ScalarC.Export

/-! Match the public declaration to its worker in the actual exported
    translation unit. A transformed worker can use a typed reconstruction
    connected to the source by the same optimizer validator as a worker
    inspected in isolation. -/
namespace Vive.Compiler.Rendered
open Core Native.ScalarC

/-- The inputs to one call of the pure exporter inside an export group.
    The symbol group controls sharing of prepared tables. -/
structure Request where
  symbol : String
  symbols : List String := [symbol]
  placement : Vive.C.Placement := .external
  options : Vive.Compiler.ExportOptions := {}
  policy : Loops.PolicyFile := {}
  binding : Option Native.BorrowedABI.Request := none
  withInterface : Bool := false

def Request.emit (r : Request) (p : Checked) (root : String) : Result Vive.C.Export := do
  let o := r.options
  let emit ← Vive.Compiler.exporter p r.symbols o.trusted o.valueRoots r.policy o.optimizer
    o.workspaceRoots r.binding o.cBinding r.withInterface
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

def Request.lower (r : Request) (graph : Checked) (name : String) (proc : CheckedProc) : Result Native.Lowering :=
  let names := if r.embedded then embeddedPrefix r.symbol else "vv_"
  let copied := r.binding.isNone && proc.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  Native.Lowering.prepare graph name names copied (admittedByteLoans := true)
    (policy := r.policy) (options := r.options.optimizer) (viewABI := r.abi)

inductive Path (source : Checked) (root : String) : Checked → Type where
  | direct : Path source root source
  | optimized (proof : Optimization.Certificate source target root) : Path source root target

def Path.isDirect : Path source root target → Bool
  | .direct => true
  | .optimized _ => false

structure ExportCall (input source : Checked) (root : String) (req : Request) where
  product : C.Export
  emitted : req.emit input root = .ok product
  original : CheckedProc
  found : source.findProc? root = some original
  target : Checked
  path : Path source root target
  call : PublicImage target root product
  typed : ∃ notes, Typing.WellTyped target root notes

/-- Issue one export, read its public function and inspect the named
    worker. Keep the input graph when it agrees at every fuel budget. -/
def readExport (input source : Checked) (root : String) (req : Request)
    (types := Typing.certify source root) : Result (ExportCall input source root req) := do
  match emitted : req.emit input root with
  | .error why => throw why
  | .ok product =>
    let w ← wrapper product
    if let .ok direct := inspectUnit source root w.adapter.target product.unit then
      if let .ok t := types then
        let call ← w.attach direct
        return ⟨product,emitted,call.image.proc,call.image.selected,source,.direct,call,t.val,t.property⟩
    let prepared ← req.prepare source root
    let chain ← compose source prepared.lowering.graph root w.adapter.target product.unit
    let call ← w.attach chain.image
    return ⟨product,emitted,chain.original,chain.selected,chain.target.graph,.optimized chain.optimization,
      call,_,chain.target.checked.typed⟩

end Vive.Compiler.Rendered
