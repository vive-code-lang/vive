-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Lock.Public

/-! The selected root, issued public C caller, shared-cell runtime
    and owned buffer header belong to the same client certificate. -/
namespace ViveProofs.Protocols.Sync.Locks

open Vive
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product produce)
open C.Sync.Lock (Image Config Choices invoke values)
open C.Sync.Native (published)

structure Issued (files : Source.Files) (req : Request) (root header text : String) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  proc : Core.CheckedProc
  selected : product.program.findProc? root = some proc
  runtime : C.Sync.Lock.Library header text
  config : Config
  client : Image product.output.unit req.symbol (product.module_.symbol root) config

def issue (files : Source.Files) (req : Request) (root header text : String) :
    Core.Result (Issued files req root header text) := do
  let some runtime := C.Sync.Lock.install header text | throw "expected the shared-cell provider and dense buffer helpers"
  match checked : Compiler.fromFiles files with
  | .error why => .error why
  | .ok input =>
    let g ← produce req input root
    match selected : g.program.findProc? root with
    | none => throw ("missing worker " ++ root)
    | some q =>
      let some c := C.Sync.Lock.suggest g.program q | throw "expected a word edit and its conditional bias"
      if ok : Image g.output.unit req.symbol (g.module_.symbol root) c then return ⟨input,checked,g,q,selected,runtime,c,ok⟩
      throw "the emitted C does not implement the shared-cell edit sequence"

namespace Issued
variable (s : Issued files req root header text)

def run (n : UInt64) (old : Option UInt64) := invoke s.product.output.unit req.symbol header text n old

theorem ordinary (valid : Choices.valid h e) (n : UInt64) :
    ∃ es, s.run n old e.usual h 15 =
      some ⟨published old (e.answer s.config n),(values s.config n e.keys).events e.path,h,es⟩ :=
  s.client.ordinary s.runtime valid n

theorem retries (free : C.Sync.Lock.Ready h x k)
    (choices : C.Sync.Lock.offers h actor service 0 ((values s.config n x).events k))
    (budget : ((values s.config n x).events k).length ≤ fuel) :
    ∃ es, C.Sync.Lock.Issued header text service 0 h ((values s.config n x).events k) h es ∧
      s.run n old service h fuel = some ⟨published old ((values s.config n x).answer k),(values s.config n x).events k,h,es⟩ :=
  s.client.completes s.runtime free choices budget

end Issued
end ViveProofs.Protocols.Sync.Locks
