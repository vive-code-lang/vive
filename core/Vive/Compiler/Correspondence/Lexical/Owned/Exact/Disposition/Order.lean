-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Inert

/-!
# The values settled by a suspended source invocation

An order is a function of the caller's public arguments, earlier
direct exchanges, and the pending request. It specifies the
values held in disposal order. A fault releases them innermost
caller first, starting at the memory supplied with the raw fault.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


abbrev Order := String → Tape → Target → Slots → List Value

def release (values : List Value) (mem : Memory) := values.foldl (fun m v => Reference.release v m) mem

def Order.current (o : Order) (call : Pending σ) :=
  o call.caller.name ⟨call.caller.args,call.caller.prior⟩ call.target call.actual

def Order.resume (o : Order) (frames : List (Pending σ)) (mem : Memory) :=
  frames.foldl (fun m frame => release (o.current frame) m) mem

@[simp] theorem Order.one (call : Pending σ) : Order.resume o [call] mem = release (o.current call) mem := rfl
@[simp] theorem Order.snoc (call : Pending σ) :
    Order.resume o (stack ++ [call]) mem = release (o.current call) (Order.resume o stack mem) := by
  simp [resume,List.foldl_append]

def Order.after_ (o : Order) (focus : Focus σ) (events : List (Event σ)) (origin : Origin σ) :=
  o.resume (Interruption.callers focus origin events) origin.mem

def Fault (p : Program) (supplied : Supply σ) (raw : FailureSupply σ) (order : Order) (root : String)
    (args : Slots) (m : Memory) (h : σ) (msg : String) (final : Memory) (k : σ) :=
  let input := Focus.start root args m h
  ∃ events focus name xs before, Paths.Reach p supplied input events focus (.request (.procedure name) xs) ∧
    p.definition name = none ∧ raw name xs focus.mem focus.host msg before k ∧
    order.after_ input events ⟨focus,.procedure name,xs,.fault msg,before,k⟩ = final

private theorem supplier {focus origin} (issue : Interruption.Reason p (Interruption.SupplyFailure g ctx.policy ctx.oracle) focus origin)
    (cause : origin.cause = .fault msg) :
    ∃ name, origin.target = .procedure name ∧ focus.next p (.request (.procedure name) origin.actual) ∧
      p.definition name = none ∧ Failed g ctx.policy ctx.oracle name origin.actual focus.mem focus.host msg origin.mem origin.host := by
  cases issue with
  | item | text => cases cause
  | call req empty failed =>
    cases cause
    cases failed with
    | worker hit leaf ran => exact ⟨_,rfl,req,empty,_,hit,by simpa using leaf,Provider.Interrupted.fault_iff.mp ran⟩

theorem faulted {order : Order} :
    Fault p (p.environment ctx) (Failed g ctx.policy ctx.oracle) order ctx.root ctx.args ctx.mem ctx.host msg final k ↔
      ∃ events origin, Interruption.Observed p ctx (Interruption.Input ctx) events origin ∧
        origin.cause = .fault msg ∧ order.after_ (Interruption.Input ctx) events origin = final ∧ origin.host = k := by
  constructor
  · rintro ⟨events,focus,name,xs,before,⟨path,query_⟩,outside,⟨q,found,leaf,run⟩,eq⟩
    refine ⟨events,⟨focus,.procedure name,xs,.fault msg,before,k⟩,⟨path,.call query_ outside ?_⟩,rfl,eq,rfl⟩
    exact .worker found (by simp [leaf]) (Provider.Interrupted.fault_iff.mpr run)
  · rintro ⟨events,origin,seen,cause,same,rfl⟩
    obtain ⟨name,target,query_,outside,issued⟩ := supplier seen.2 cause
    refine ⟨events,origin.focus,name,origin.actual,origin.mem,⟨seen.1,query_⟩,outside,issued,?_⟩
    simpa only [←target,←cause] using same

def Conforms (p : Program) (ctx : Session g σ) (order : Order) :=
  ∀ {a : Location σ} {name ts args ws y z xs parents}, Active p ctx a →
    a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z) →
    prepareCall a.slots args ws = .ok (some (xs,parents)) → name ∈ Typing.Faults.potential g →
    ∀ m, ParallelReturn.unwind [Provider.save a.frame args parents y z] m =
      release (order.current ⟨a.expose p,.procedure name,xs⟩) m

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
