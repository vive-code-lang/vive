-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.TaskPair.Comparison

/-! Check the same task-pair contract against the selected source graph,
    the emitted public pthread caller and its installed atomic provider. -/
namespace ViveProofs.Protocols.Sync.TaskPair

open Vive
open Compiler.Rendered (Request)
open Compiler.Rendered.Callbacks (Product produce)
open C.Sync.TaskPair
open C.Sync.Source (choice)
open C.Sync.Runtime (Installed State)
open Core.Reference.Interleaving.Segments (span)

structure Issued (files : Source.Files) (req : Request) (root text : String) where
  input : Core.Checked
  checked : Compiler.fromFiles files = .ok input
  product : Product req input root
  proc : Core.CheckedProc
  selected : product.program.findProc? root = some proc
  runtime : Installed text
  config : Config
  source : Selected product.program proc root config
  client : Generated.Image product.output.unit req.symbol (product.module_.symbol root) config

def issue (files : Source.Files) (req : Request) (root text : String) : Core.Result (Issued files req root text) := do
  if rt : Installed text then
    match checked : Compiler.fromFiles files with
    | .error why => .error why
    | .ok input =>
      let g ← produce req input root
      match selected : g.program.findProc? root with
      | none => throw ("missing worker " ++ root)
      | some q =>
        let some c := suggest g.program q | throw "expected a job bias and two sibling replies"
        let source ← select selected c
        let img ← Generated.checkImage g.output.unit req.symbol (g.module_.symbol root) c
        return ⟨input,checked,g,q,selected,rt,c,source,img⟩
  else throw "expected the synchronization provider"

namespace Issued
variable (s : Issued files req root text) {h : State} (free : Fresh h.words (choice e h 0))

abbrev run := Generated.invoke s.product.output.unit req.symbol text

include s free

theorem equivalent : Typed.Behavior s.runtime e s.product.program s.proc cfg banks w h n val xs k ↔
    Generated.Behavior s.product.output.unit req.symbol text old n (choice e h 0) h.words val xs k :=
  s.source.equivalent s.runtime free s.client

theorem criterion : Typed.Returns s.runtime e s.product.program s.proc cfg pol banks w h admit n clk ↔
    Typed.Timely s.source.plan s.runtime e cfg pol banks w h admit n clk :=
  s.source.criterion s.runtime free

theorem fair (order : C.Sync.Source.Fair clk) :
    ∃ len go i, Typed.ResultAt s.runtime e s.product.program s.proc cfg pol banks w h (span clk 0 len) admit n
      (s.config.answer n (choice e h 0) go) (history n (choice e h 0) go i) :=
  s.source.fair s.runtime free order

theorem native_fair (order : C.Sync.Joined.Fair seq_) :
    ∃ len i, s.run old n (choice e h 0) started (C.Sync.Joined.selection seq_ 0 len) h.words =
      some ⟨C.Sync.Native.published old (s.config.answer n (choice e h 0) started),history n (choice e h 0) started i,h.words⟩ :=
  s.client.fair s.runtime.atom free order

end Issued
end ViveProofs.Protocols.Sync.TaskPair
