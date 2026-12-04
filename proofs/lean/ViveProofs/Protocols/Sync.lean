-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Library
import ViveProofs.Protocols.Sync.Workers
import ViveProofs.Protocols.Sync.Locks
import ViveProofs.Protocols.Sync.TaskPair
import ViveProofs.Protocols.Sync.Transfers
import ViveProofs.Protocols.Sync.Joined
import ViveProofs.Protocols.Sync.IssuedJoin

/-! The raw runtime and the compiled library instance are separate
    inputs. A linked instance checks both and retains the selected
    body, so its public result theorem refers to the actual graph. -/
namespace ViveProofs.Protocols.Sync

open Vive.C.Sync
open Vive.Core.Reference.Library.Cancellation (Operation)
open Library (Body Contract)

structure Installed (text : String) (files : Vive.Source.Files) (root name : String) (kind : Contract) where
  runtime : Atomic.Checked text
  body : Body files root name kind

private def link (text : String) (src : Vive.Core.Result (Body files root name kind)) :
    Vive.Core.Result (Installed text files root name kind) := do
  if ok : Atomic.Checked text then return ⟨ok,←src⟩
  else throw "the supplied atomic runtime does not satisfy the word-operation contract"

def word (op : Atomic.Op) (text : String) (files : Vive.Source.Files) (root name : String) :=
  link text (Library.capture (kind := Atomic.Public.Plan op)
    (fun p q => (Atomic.Public.select op p q).map .ok) files root name)

theorem word_correct {q : Atomic.Request} (s : Installed text files root name (Atomic.Public.Plan q.op))
    (a : Atomic.Allocator) (h : Atomic.State) (allocated : q.allocation (a h)) (live : Atomic.Live h.heap)
    (ready : Atomic.Ready h.heap q) (policy : Vive.Core.RunPolicy) (mem : Vive.Core.Reference.Memory) :
    ∃ out, Atomic.run text h.heap q = some out ∧
      Atomic.Public.Replays s.body.program s.body.proc policy q text a h mem out ∧
      Atomic.spec h.project q = some ((h.next out).project,out.reply) ∧ Atomic.Live out.heap :=
  Atomic.Public.correct s.body.protocol s.runtime allocated live ready policy mem

abbrev Token (op : Operation) (p : Vive.Core.Checked) (q : Vive.Core.CheckedProc) := PLift (op.checked p q)

def token (op : Operation) (text : String) (files : Vive.Source.Files) (root name : String) :=
  link text (Library.capture (kind := Token op)
    (fun p q => if ok : op.checked p q then some (.ok ⟨ok⟩) else none) files root name)

def call (s : Installed text files root name (Token op)) (key : UInt64) : Cancel.Call :=
  ⟨op,key,s.body.program,s.body.proc,s.body.protocol.down⟩

open Vive.Core.Reference.Library in
theorem token_correct (s : Installed text files root name (Token op))
    (a : Atomic.Allocator) (h : Atomic.State) (live : Atomic.Live h.heap)
    (ready : Atomic.Ready h.heap (Cancel.request key (a h) op)) (policy : Vive.Core.RunPolicy) (mem : Vive.Core.Reference.Memory) :
    ∃ out event stop, Atomic.run text h.heap (Cancel.request key (a h) op) = some out ∧
      Cancel.Plays op key text a s.body.program s.body.proc policy mem h stop out ∧
      Cancellation.Change h.project event (h.next out).project ∧
      Cancellation.Response key op event stop ∧ Atomic.Live out.heap :=
  Cancel.correct s.runtime s.body.protocol.down a h live ready policy mem

end ViveProofs.Protocols.Sync
