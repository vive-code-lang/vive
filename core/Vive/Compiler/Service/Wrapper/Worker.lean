-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Execution
import Vive.Compiler.Service.Run

/-!
# Mapping a terminal stock worker to the native service interface

The result contract exposes public scalar contents, the banks of the
public slots, the recorded releases and the final library state. Each
bank's receipt stack is built by the caller from that release stream.
A fault exposes only the negative status to the caller.
-/
namespace Vive.Compiler.Service.Wrapper
open Core Reference
open Runtime.Service (RunOptions)
open Scheduler (World)
open C.Service (Report Response Worker)
open Launch (Stock)
variable {g : Checked} {cfg : RunOptions}

/-- The unobserved wrapper publishes the Boolean exit as its process
code. The observed wrapper publishes the entire structured report.
A terminal fault uses the native failure exit in both modes. -/
def expected (observe : Bool) : Result String → Result Response
  | .ok text => (Report.decode text).map (Response.ordinary observe)
  | .error _ => .ok .failure

private def scalar : Option Value → Option UInt64
  | some (.word w) => some w
  | _ => none

private def bank (r : System.Row) : C.Service.Row :=
  {bank := r.bank.toUInt64,next := r.next.toUInt64,saved := r.saved}

private def actions (r : Resource.Receipt) : String :=
  match r.action with | .abort => "abort" | .finish => "finish" | .dispose => "dispose"

private def protocols (held : Standard.Local) (s : Standard.Shared 3) : C.Service.Libraries :=
  let q := s.1.2
  let txn := s.2.2
  { fifo := ⟨q.sent.map Protocol.Value.bits,q.received.length,q.ends.rx⟩,
    publication := held.2.1.map AtomicLibrary.Local.value,
    applied := txn.applied.toUInt32, receipt := txn.receipts.head?.map actions }

def project (n : Nat) (stop : Machine.Stop) (held : Standard.Local) (banks : Array System.Row) (world : World) : Worker :=
  match stop with
  | .fault _ => ⟨-1,[],C.Service.Row.initial n,[],{}⟩
  | .returned ok slots =>
    let releases := world.memory.released.toList.filterMap fun id => world.allocations[id]?.map fun (k,e) => (k.toUInt64,e.toUInt64)
    ⟨if ok then 1 else 0,(slots.toList.take n).map scalar,(banks.toList.take n).map bank,releases,protocols held world.protocols⟩

structure Completion where
  worker : Worker
  text : Result String

def completion (root : CheckedProc) : Result Stock → Option Completion
  | .ok (.returned s h b,w) =>
    some ⟨project root.decl.args.length s h b w,Launch.encode root (Scheduler.report s h b w)⟩
  | _ => none

private theorem text_of (done : completion q raw = some info) : Launch.report q raw = info.text := by
  unfold completion at done
  split at done
  · cases done; rfl
  · contradiction

def completed (g : Checked) (cfg : RunOptions) : Option Completion :=
  Launch.observeStock g (fun _ => none) completion cfg

theorem reported (done : completed g cfg = some info) : run g cfg = info.text := by
  unfold completed Launch.observeStock at done
  split at done
  · contradiction
  · rename_i q grants hit
    rw [Launch.reads hit]
    exact text_of done

private theorem present (h : Launch.report q raw = .ok text) : ∃ info, completion q raw = some info := by
  cases raw with
  | error why => cases h
  | ok state =>
    obtain ⟨t,w⟩ := state
    cases t with
    | returned => exact ⟨_,rfl⟩
    | active | joining => cases h

theorem captures (ok : run g cfg = .ok text) : ∃ info, completed g cfg = some info := by
  unfold completed Launch.observeStock
  split
  · rename_i why missing
    simp [run,runWith,missing,bind,Except.bind] at ok
  · rename_i q grants hit
    rw [Launch.reads hit] at ok
    exact present ok

theorem returned (ready : entry g.declineAssembly = .ok (q,grants))
    (end_ : Launch.stock g.declineAssembly q grants cfg = .ok (.returned stop held banks,w)) :
    completed g cfg = some ⟨project q.decl.args.length stop held banks w,Launch.encode q (Scheduler.report stop held banks w)⟩ := by
  simp only [completed,Launch.observeStock,ready,end_,completion]

def explore (g : Checked) (s : Launch.Domain) (done : Launch.Continue s (completed g) f) : Launch.Build s f :=
  Launch.exploreStock Launch.Profiles.collect g (fun _ => none) completion s done

def cases (g : Checked) : Launch.Profiles {} (completed g) [] :=
  explore g {} (fun t x _ ok => Launch.Profiles.single t x ok) []

end Vive.Compiler.Service.Wrapper
