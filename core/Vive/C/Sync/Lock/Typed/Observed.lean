-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Comparison
import Vive.C.Sync.Lock.Observed
import Vive.Core.Reference.Interleaving.Segments.Terminal

/-! Compare each actual terminating source and public C invocation under aligned lock choices. A finite priority list can be replayed as a prefix of an instruction clock. Once the source task has returned it has the same stop, live slots and host as the reference receipt. A returned C invocation has completed the entire corresponding request journal. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

variable {q : Core.CheckedProc} {actor : Nat} {w : World} {h : Host} {old : Option UInt64}

def execute (engine : Installed text) (e : Services) (p : Core.Checked) (q : Core.CheckedProc) (policy : Core.RunPolicy)
    (opt : Options) (banks : Array System.Row) (admit : Permit) (w : World) (h : Host) (n : UInt64) (ticks : List Nat) :=
  Hosted.run (driver engine e) p opt policy (Execution.start q #[some (.word n),none] banks) (w,h) ticks admit

def StateAt (val : Option UInt64) (n : UInt64) (xs : List (Message UInt64))
    (w : World) (h : Host) (stop : Machine.Stop) (v : World) (last : Host) :=
  ∃ slots, stop = .returned val.isSome slots ∧ slots[0]? = some (some (.word n)) ∧ slots[1]? = some (val.map Value.word) ∧
    v.memory = returnedMem w.memory ∧ Runtime.Restored h last ∧ history last = history h ++ packets xs

variable {store : Heap} {ids : Keys} {k : PathKind} {service : Service} {n arg : UInt64} {policy : Core.RunPolicy} {fuel : Nat}
variable (typed : Checked p q name cfg) (engine : Installed text) (runtime : Library header text)
  (loc : Ready store ids k) (supply_ : offers store actor service 0 ((values cfg n ids).events k))
  (same : Reads engine (values cfg n ids) service e h 0 (messages (values cfg n ids) k))
  (alloc : Allocator service policy w.memory) (names : FreshKeys store h.heap)
  (cost : ((values cfg n ids).events k).length ≤ fuel)


include typed engine loc supply_ same alloc names in
theorem Checked.returned (ret : execute engine e p q policy opt banks admit w h n ticks = .ok (.returned stop grants bs,end_,t)) :
    grants = noGrants ∧ StateAt ((values cfg n ids).answer k) n (messages (values cfg n ids) k) w h stop end_ t := by
  let clk := Segments.clock ticks
  rw [←Segments.interval ticks] at ret
  obtain ⟨_,slots,_,_,_,ran,arg_,out,mem,rest,log,_⟩ :=
    typed.source (opt := opt) (banks := banks) (admit := admit) (clock := clk) engine loc supply_ same alloc names
  cases Segments.same ret ran
  exact ⟨rfl,slots,rfl,arg_,out,mem,rest,log⟩

def Same (cfg : Config) (n : UInt64) (ids : Keys) (k : PathKind) (w : World) (h : Host) (stop : Machine.Stop) (v : World) (last : Host)
    (store : Heap) (old : Option UInt64) (out : Published) :=
  let payload := values cfg n ids
  let trace := messages payload k
  let val := payload.answer k
  StateAt val n trace w h stop v last ∧
    out.value = Native.published old val ∧ out.journal = trace.map (Message.physical payload) ∧ out.heap = store

include typed engine runtime loc supply_ same alloc names in
theorem Checked.observed (image : Image u pub sym cfg)
    (ret : execute engine e p q policy opt banks admit w h n ticks = .ok (.returned stop grants bs,end_,t))
    (target_ : invoke u pub header text n old service store fuel = some out) :
    grants = noGrants ∧ Same cfg n ids k w h stop end_ t store old out ∧
      out.journal.length ≤ fuel ∧ Lock.Issued header text service 0 store out.journal store out.effects := by
  obtain ⟨grants,source⟩ := typed.returned engine loc supply_ same alloc names ret
  obtain ⟨size,ops,result_,xs,rest⟩ := image.observation runtime loc supply_ target_
  refine ⟨grants,⟨source,result_,?_,rest⟩,?_⟩
  · rw [physical]; exact xs
  · rw [xs]; exact ⟨size,ops⟩

end Vive.C.Sync.Lock.Typed
