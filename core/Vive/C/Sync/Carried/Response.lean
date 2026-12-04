-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Classification
import Vive.C.Sync.Carried.Comparison

/-! Issue a linked shared method from its actual caller arguments and runtime hook decisions. The typed host supplies the initial table’s liveness, and the backing invariant supplies the payload of lock and close. Classification derives the scenario, its metadata, the projected live frames and the full shared post-state. The reservation policy can either be given or reconstructed from the physical allocator. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}
open Typed (Host Options Permit)
open Core.Reference.Scheduler (World)
open Core.Reference.Interleaving.Segments (Clock)
variable {q : Core.CheckedProc} {src : Core.Checked} {state : Host} {w : World}
variable {op : Invocation α}

def Response (ln : Linked src q u sym name op.role) (lib : Runtime.Installed text) (header : String)
    (e : Choices) (view : α → Value) (cfg : Options) (pol : Core.RunPolicy) (banks : Array System.Row)
    (admit : Permit) (clk : Clock) (w : World) (state : Host) (h : Heap α) (n : Nat) :=
  ∃ s x old,
    describes h e op s x old ∧
    op.inputs = x.values.inputs s.role ∧ op.args view = Typed.args (sample view x pol w.memory) s.role ∧
    Common src q s ln.target lib header e view x old cfg pol banks admit clk w state h n ∧
    Packed (s.final_ e x h old)

private theorem execute (ln : Linked src q u sym name r) (sameRole : r = s.role)
    (lib : Runtime.Installed text) (support : Lock.Library header text)
    (ok : s.ready e x h old) (same : state.heap = project view h) (inv : Packed h) (owns : attached s x old)
    (funds : Agreed r e pol w.memory ln.target.ty.size) (n : Nat) :
    Common src q s ln.target lib header e view x old cfg pol banks admit clk w state h n ∧ Packed (s.final_ e x h old) := by
  subst r
  exact ln.preserves lib support ok same inv owns funds n

variable (ln : Linked src q u sym name op.role) (lib : Runtime.Installed text) (support : Lock.Library header text)
    (same : state.heap = project view h) (inv : Packed h) (ready : admissible h e op)
include ln lib support same inv ready

theorem Linked.serves (funds : Agreed op.role e pol w.memory ln.target.ty.size) (n : Nat) :
    Response ln lib header e view cfg pol banks admit clk w state h n := by
  obtain ⟨s,x,old,capture_,valid,owned⟩ := classify inv (live_heap same) ready
  refine ⟨s,x,old,⟨capture_,valid,owned⟩,?_,?_,?_⟩
  · rw [←capture_,inputs_capture]
  · rw [←capture_,args_capture]
  · exact execute ln (by rw [←capture_,role_capture]) lib support valid same inv owned funds n

theorem Linked.invokes (n : Nat) :
    Response ln lib header e view cfg (policy e w.memory ln.target.ty.size) banks admit clk w state h n :=
  ln.serves lib support same inv ready agreed n

end Vive.C.Sync.Carried
