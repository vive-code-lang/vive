-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Timers
import Vive.C.Sync.Source.Receipt

/-! A source return is a hosted scheduler receipt with the initial word preserved, the optional result in its actual slot, a complete chronological list of provider calls and a restored allocation table. Prepare the initial active frame and instantiate each checked return path with the replies recorded by the physical runtime. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}
open Source (Move Play priority index)
variable {tm t : Timer p} {nodes : List (Node (Head p))} {last : Last c z}
open Source (Permit Events)
open Scheduler (World Activation)
variable {lib : Installed text} {e : Runtime.Choices} {h k : State} {w : World} {cfg : Segments.Options} {admit : Permit}
open Scheduled (Note)

def Sample.keys (x : Sample z) := x.runtime.keys
def Sample.arg (x : Sample z) := x.keys.count

def entry (q : Core.CheckedProc) (arg : UInt64) (banks : Array System.Row) := Execution.start q #[some (.word arg),none] banks

private theorem start_eq (x : Sample z) : (env x).slots #[field (param z),.vacant] = #[some (.word x.arg),none] := by
  have h := Source.scalar x.runtime (param z)
  rw [argument x] at h
  change #[(Source.env x.runtime).value (field (param z)),none] = _
  rw [h]; rfl

theorem PlanAt.begins (pl : PlanAt r c z) (x : Sample z) (banks : Array System.Row) :
    ∃ a, entry r.body x.arg banks = .active a ∧ (cursor r z).at (env x) a := by
  unfold entry Execution.start
  rw [Entry.ungranted _ pl.ungranted,←start_eq x]
  exact ⟨_,rfl,Segments.Cursor.begins pl.vacant (env x)⟩

def values (arg : UInt64) (out : Option UInt64) (slots : Slots) :=
  slots[0]? = some (some (.word arg)) ∧ slots[1]? = some (out.map Value.word)

abbrev Receipt (lib : Installed text) (e : Runtime.Choices) (p : Core.Checked) (cfg : Segments.Options) (policy : Core.RunPolicy)
    (t : Scheduler.Task) (w : World) (h : State) (ticks : List Nat) (admit : Permit)
    (arg : UInt64) (result : Option UInt64) (log : List Note) (table : Atomic.Heap) :=
  Source.Delivered lib e p cfg policy t w h ticks admit result.isSome (values arg result) log table

private theorem val_eq (x : Sample z) (v : Option Term) :
    (env x).value (value v) = (v.map x.keys.env.eval).map Value.word := by
  cases v <;> first | rfl | exact Source.scalar _ _

theorem total_eq (x : Sample z) : x.keys.env.eval (total c z) = c.result x.arg := by
  unfold total
  split
  · rename_i yes
    have eq : x.arg = 0 := of_decide_eq_true (x.eq.trans yes)
    rw [eq]; rfl
  · have eq := (congrArg (x.keys.env.eval ∘ c.expression) x.eq.symm).trans (expression_eq c x.keys)
    exact eq

private theorem output {head : Head p} {t : Segments.Thread} (tag : reports z val head) (seen : head.at (env x) t) :
    ∃ slots banks, t = Scheduler.Task.returned (.returned (val.map x.keys.env.eval).isSome slots) noGrants banks ∧
      values x.arg (val.map x.keys.env.eval) slots := by
  cases head
  · contradiction
  · rename_i flag cells
    obtain ⟨rfl,input,out⟩ := of_decide_eq_true tag
    obtain ⟨bs,rfl⟩ := seen
    refine ⟨(env x).slots cells,bs,by simp,?_,?_⟩
    · simp only [Library.Adapter.Env.slots,Array.getElem?_map,input]
      exact congrArg some ((Source.scalar x.runtime _).trans (congrArg (some ∘ Value.word) (argument x)))
    · simp only [Library.Adapter.Env.slots,Array.getElem?_map,out]
      exact congrArg some (val_eq x val)

theorem Answer.ret {cur : Cursor p} (ans : Answer z cur rs out) (owned : cur.at (env x) a) (mem : w.memory = x.runtime.memory)
    (hist : Events lib e h (notes x.keys rs) k) (end_ : k.words = table) (clk : Clock) (i : Nat) :
    Receipt lib e p cfg x.runtime.policy (.active a) w h (span clk i ans.route.length) admit x.arg
      (out.map x.keys.env.eval) (notes x.keys rs) table := by
  obtain ⟨u,v,run,m,last⟩ := ans.route.runs (x := x) (cfg := cfg) (admit := admit) (hist.supplies (x := x.runtime)) owned mem clk i
  obtain ⟨slots,banks,rfl,output⟩ := output ans.found last
  exact ⟨slots,banks,v,k,run,m.trans mem.symm,output,hist,end_⟩

abbrev ResultAt (lib : Installed text) (e : Runtime.Choices) (p : Core.Checked) (r : Core.CheckedProc) (cfg : Segments.Options)
    (policy : Core.RunPolicy) (banks : Array System.Row) (w : World) (h : State) (ticks : List Nat) (admit : Permit)
    (arg : UInt64) (val : Option UInt64) (log : List Note) :=
  Receipt lib e p cfg policy (entry r arg banks) w h ticks admit arg val log h.words

theorem PlanAt.immediate (pl : PlanAt r c z) (mem : w.memory = x.runtime.memory) (log : Events lib e h (notes x.keys Recipe.denial) k)
    (end_ : k.words = h.words) (clk : Clock) (i : Nat) :
    ResultAt lib e p r.body cfg x.runtime.policy banks w h (span clk i pl.failed.route.length) admit x.arg none (notes x.keys Recipe.denial) := by
  obtain ⟨a,eq,own⟩ := pl.begins x banks
  unfold ResultAt
  rw [eq]
  exact pl.failed.ret own mem log end_ clk i

end Vive.C.Sync.TaskPair.Typed
