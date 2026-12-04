-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Carried.Execution

/-! Check the selected shared-cell method inside an actual issued client.
    Its native behavior is parametric in the complete carried object. -/
namespace ViveProofs.Protocols.Sync.Transfers

open Vive
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product produce)
open C.Sync.Carried

structure Issued (files : Source.Files) (req : Request) (root method header text : String) (op : Role) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  proc : Core.CheckedProc
  selected : product.program.findProc? method = some proc
  named : role proc.decl.sourceName = some op
  runtime : C.Sync.Lock.Library header text
  client : Plan product.output.unit (product.module_.symbol method) op

def issue (files : Source.Files) (req : Request) (root method header text : String) (op : Role) :
    Core.Result (Issued files req root method header text op) := do
  let some rt := C.Sync.Lock.install header text | throw "expected the shared provider and its dense buffer helpers"
  match checked : Compiler.fromFiles files with
  | .error why => .error why
  | .ok input =>
    let g ← produce req input root
    match selected : g.program.findProc? method with
    | none => throw ("missing method " ++ method)
    | some q =>
      if named : role q.decl.sourceName = some op then
        let some client := plan? g.output.unit (g.module_.symbol method) op | throw "expected a shared-cell transfer"
        return ⟨input,checked,g,q,selected,named,rt,client⟩
      throw "expected the selected shared-cell method"

theorem Issued.executes {s : Scenario} (src : Issued files req root method header text s.role)
    (ok : s.ready e x h old) (n : Nat) : Completes src.client header text e h x old n :=
  src.client.executes src.runtime ok n

end ViveProofs.Protocols.Sync.Transfers
