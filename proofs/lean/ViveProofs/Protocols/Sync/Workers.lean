-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Workers.Link

/-! A worker issued in the actual translation unit of a public Vive
    entry. Checking the provider source and both paths of the selected
    method gives agreement on every admitted call to that method. -/
namespace ViveProofs.Protocols.Sync

open Vive
open C.Sync
open C.Sync.Workers (Role Binding Equivalent)
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product produce)

structure Issued (files : Source.Files) (req : Request) (root name text : String) (role : Role) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  proc : Core.CheckedProc
  selected : product.program.findProc? name = some proc
  runtime : Atomic.Checked text
  worker : Binding product.program proc product.output.unit (product.module_.symbol name) role

def issue (files : Source.Files) (req : Request) (root name text : String) (role : Role) :
    Core.Result (Issued files req root name text role) := do
  if runtime : Atomic.Checked text then
    match checked : Compiler.fromFiles files with
    | .error why => .error why
    | .ok input =>
      let g ← produce req input root
      match picked : g.program.findProc? name with
      | none => throw ("missing worker " ++ name)
      | some q =>
        let some b := Workers.connect g.program q g.output.unit (g.module_.symbol name) role
          | throw ("source and emitted worker need the requested synchronization operation at " ++ name)
        return ⟨input,checked,g,q,picked,runtime,b⟩
  else throw "the supplied C runtime does not implement the atomic word operations"

theorem Issued.equivalent (s : Issued files req root name text role)
    (a : Atomic.Allocator) (h : Atomic.State) (live : Atomic.Live h.heap)
    (ready : Atomic.Ready h.heap (role.request x y z (a h))) (policy : Core.RunPolicy) (m : Core.Reference.Memory) :
    Equivalent s.worker text a h policy m x y z :=
  s.worker.equivalent s.runtime a h live ready policy m

end ViveProofs.Protocols.Sync
