-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Carried.Observed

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

namespace Issued

variable {s : Scenario} (v : Issued files req root method header text s.role)

def instructions (i : Issued files req root method header text op) := Typed.select i.selected op

variable (g : Typed.Selection v.product.program v.proc method s.role) (lib : C.Sync.Runtime.Installed text)
  {h : C.Sync.Lock.Heap α} {x : Input α} {w : Core.Reference.Scheduler.World} {state : Typed.Host}
  (ok : s.ready e x h old) (same : state.heap = project view h) (inv : Packed h) (owns : attached s x old)
include g inv owns ok same

theorem corresponds (alloc : Agreed s.role e pol w.memory v.client.ty.size) (n : Nat) :
    Common v.product.program v.proc s v.client lib header e view x old cfg pol banks admit clk w state h n ∧
      Packed (s.final_ e x h old) :=
  (Linked.mk g v.client).preserves lib v.runtime ok same inv owns alloc n

theorem realizes (n : Nat) :
    Common v.product.program v.proc s v.client lib header e view x old cfg (policy e w.memory v.client.ty.size) banks admit clk w state h n ∧
      Packed (s.final_ e x h old) :=
  (Linked.mk g v.client).realizes lib v.runtime ok same inv owns n

theorem observed (alloc : Agreed s.role e pol w.memory v.client.ty.size)
    (ret : C.Sync.Carried.executes lib s e (sample view x pol w.memory) n v.product.program v.proc cfg banks admit w state ticks =
      .ok (.returned stop grants bs,after_,k))
    (worker : v.client.run header text x (picks e (s.count n)) h fuel = some out) :
    grants = Core.Reference.Interleaving.noGrants ∧ Matches view (sample view x pol w.memory) s n x state out stop after_ k :=
  (Linked.mk g v.client).observed lib v.runtime ok same inv owns alloc ret worker

end Issued
section Arguments

variable {op : Invocation α} (issued : Issued files req root method header text op.role)
  (typed : Typed.Selection issued.product.program issued.proc method op.role)
  (lib : C.Sync.Runtime.Installed text) {state : Typed.Host} {h : C.Sync.Lock.Heap α} {w : Core.Reference.Scheduler.World}
  (same : state.heap = project view h) (inv : Packed h) (ok : admissible h e op)
include typed same inv ok

theorem Issued.invokes (n : Nat) :
    Response (Linked.mk typed issued.client) lib header e view cfg (policy e w.memory issued.client.ty.size) banks admit clk w state h n :=
  (Linked.mk typed issued.client).invokes lib issued.runtime same inv ok n

theorem Issued.serves (funds : Agreed op.role e pol w.memory issued.client.ty.size) (n : Nat) :
    Response (Linked.mk typed issued.client) lib header e view cfg pol banks admit clk w state h n :=
  (Linked.mk typed issued.client).serves lib issued.runtime same inv ok funds n

end Arguments

end ViveProofs.Protocols.Sync.Transfers
