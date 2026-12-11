-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Rendered.Callbacks.Binding
import Vive.C.Sync.Lock.Typed.Observed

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

open C.Sync.Lock
open Typed (Checked Corresponds sourcePolicy exported)

def instructions := Typed.select s.selected s.config

variable (source : Checked s.product.program s.proc root s.config) (installed : C.Sync.Runtime.Installed text)
    {h : Heap} {state : Typed.Host} {world : Core.Reference.Scheduler.World}

def Common (installed : C.Sync.Runtime.Installed text) (driver_ : Typed.Services)
    (policy : Core.RunPolicy) (opt : Core.Reference.Interleaving.Segments.Options) (banks : Array System.Row)
    (admit : Typed.Permit) (clock : Nat → Nat)
    (world : Core.Reference.Scheduler.World) (state : Typed.Host) (h : Heap) (n : UInt64) (x : Keys) (k : PathKind)
    (old : Option UInt64) (service : Service) (fuel : Nat) :=
  Corresponds installed driver_ s.product.program s.proc policy opt banks admit clock world state n (values s.config n x) k h service header
    (exported s.product.output.unit req.symbol header text n old service h fuel)

include source in
theorem corresponding (free : Typed.FreshKeys h state.heap) (valid : Choices.valid h e)
    (funds : Typed.Allocator e.usual policy world.memory) :
    s.Common installed (Typed.usual e) policy opt banks admit clock world state h n e.keys e.path old e.usual 15 :=
  source.ordinary installed s.runtime free s.client valid funds

include source in
theorem realizes (names : Typed.FreshKeys h state.heap) (free : Ready h x k)
    (choices : offers h actor service 0 ((values s.config n x).events k))
    (budget : ((values s.config n x).events k).length ≤ fuel) :
    s.Common installed (Typed.decisions (values s.config n x) service k state) (sourcePolicy service world.memory)
      opt banks admit clock world state h n x k old service fuel :=
  source.realizes installed s.runtime free choices names budget s.client

theorem budget (free : Ready h x k) (choices : offers h actor service 0 ((values s.config n x).events k)) :
    (s.run n old service h fuel).isSome ↔ k.cost ≤ fuel :=
  s.client.budget s.runtime free choices

include source in
theorem observed (free : Ready h x k) (choices : offers h actor service 0 ((values s.config n x).events k))
    (perCall : Typed.Reads installed (values s.config n x) service drv state 0 (Typed.messages (values s.config n x) k))
    (funds : Typed.Allocator service policy world.memory) (names : Typed.FreshKeys h state.heap)
    (actual : Typed.execute installed drv s.product.program s.proc policy opt banks admit world state n ticks =
      .ok (.returned stop grants bs,end_,next))
    (target_ : s.run n old service h fuel = some out) :
    grants = Core.Reference.Interleaving.noGrants ∧ Typed.Same s.config n x k world state stop end_ next h old out ∧
      out.journal.length ≤ fuel ∧ C.Sync.Lock.Issued header text service 0 h out.journal h out.effects :=
  source.observed installed s.runtime free choices perCall funds names s.client actual target_

end Issued
end ViveProofs.Protocols.Sync.Locks
