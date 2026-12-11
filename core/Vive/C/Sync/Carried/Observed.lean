-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Response
import Vive.C.Sync.Carried.Typed.Observed
import Vive.C.Sync.Lock.Budgets

/-! Compare actual completed executions at arbitrary source priorities and C request budgets. The physical budget is sufficient exactly when it covers the entire script. The typed machine’s real return agrees with the C status, projected live slots, heap and ordered provider replies, and preserves the invariant on the backing allocations. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library (Prefix)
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
open Core.Reference Interleaving

abbrev Outcome α := Lock.Outcome (Register UInt64 α) Unit α

theorem Plan.fuel (pl : Plan u sym s.role) (lib : Lock.Library header text) (ok : s.ready e x h old) (n : Nat) :
    let xs := x.values.ops s.role s.decision (s.count n)
    ∃ es, ∀ k, pl.run header text x (picks e (s.count n)) h k =
      if xs.length ≤ k then some ⟨x.values.out s.role s.decision,xs,s.final_ e x h old,es⟩ else none := by
  obtain ⟨es,_,work⟩ := pl.executes lib ok n
  let out : Outcome α := ⟨x.values.out s.role s.decision,x.values.ops s.role s.decision (s.count n),s.final_ e x h old,es⟩
  exact ⟨es,fun k => Lock.Engine.exact_budget (out := out) (n := k) work⟩

def executes (lib : Runtime.Installed text) (s : Scenario) (e : Choices) (arg : Typed.Sample) (n : Nat)
    (src : Core.Checked) (q : Core.CheckedProc) (cfg : Options) (banks : Array System.Row)
    (admit : Permit) (w : World) (state : Host) (ticks : List Nat) :=
  Hosted.run (Runtime.driver lib (Typed.picks e.source (state.past.length+s.count n))) src cfg arg.policy
    (Typed.entry q arg s.role banks) (w,state) ticks admit

def Matches (view : α → Value) (arg : Typed.Sample) (s : Scenario) (n : Nat) (x : Input α)
    (state : Host) (actual : Outcome α) (stop : Machine.Stop) (w' : World) (k : Host) :=
  let xs := s.role.calls s.decision (s.count n)
  ∃ slots_,
    stop = .returned (actual.value.status == .success) slots_ ∧ Prefix (visible view actual.value s.role) slots_ ∧
    w'.memory = Typed.finalMem arg.policy arg.mem s.role s.decision ∧
    k.heap = project view actual.heap ∧ k.words = state.words ∧ Packed actual.heap ∧
    Typed.journal k = Typed.journal state ++ xs.filterMap (Typed.note arg) ∧ actual.journal = xs.map (Call.physical x.values)

theorem Linked.observed (ln : Linked src q u sym name s.role) (lib : Runtime.Installed text) (support : Lock.Library header text)
    (ok : s.ready e x h old) (same : state.heap = project view h) (inv : Packed h) (link : attached s x old)
    (alloc : Agreed s.role e pol w.memory ln.target.ty.size)
    (ret : executes lib s e (sample view x pol w.memory) n src q cfg banks admit w state ticks = .ok (.returned stop grants bs,v,k))
    (c_ret : ln.target.run header text x (picks e (s.count n)) h fuel = some out) :
    grants = noGrants ∧ Matches view (sample view x pol w.memory) s n x state out stop v k := by
  let valid := fun clk => ln.preserves (cfg := cfg) (banks := banks) (admit := admit) (clk := clk) lib support ok same inv link alloc n
  obtain ⟨tags,slots_,stop_,slots,mem,heap,word,log⟩ := Typed.all (fun clk => (valid clk).1.1) ret
  obtain ⟨⟨_,val,es,status_,output,issued_,run⟩,preserved⟩ := valid id
  have eq := Lock.Engine.unique c_ret (run _ (Nat.le_refl _))
  subst out
  have tag : (val.status == .success) = s.decision.ok := by rw [status_]; cases s.decision.ok <;> rfl
  refine ⟨tags,slots_,?_,?_,mem,heap,word,preserved,log,rfl⟩
  · change stop = .returned (val.status == .success) slots_; rw [tag]; exact stop_
  · change Prefix (visible view val s.role) slots_; rw [output]; exact slots

end Vive.C.Sync.Carried
