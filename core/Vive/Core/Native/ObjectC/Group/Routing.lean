-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Program
import Vive.Core.Native.ObjectC.Machine.Image
import Vive.Core.Native.ObjectC.Machine.Declarations
import Vive.Core.Native.ObjectC.Group.Protection
import Vive.Core.Native.ObjectC.Partition.Plan

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Code)
open C.Objects.Group (Statement Route)
open C.Objects.Group (Invocation)
open Analysis.Reachable

abbrev Key := String × String

structure Member (p : Checked) (u : C.TranslationUnit) where
  key : Key
  proc : CheckedProc
  callViews : Thunk (Std.HashSet Nat)
  found : p.findProc? key.1 = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u key.2 = some worker
  layout : Machine.layout proc worker
  types : Machine.Declared p.records proc worker
  anchors : Plan
  aliases : Partition.Plan
  body : Typing.body proc
  callback : proc.decl.callback.isNone

def member (p : Checked) (u : C.TranslationUnit) (table : C.Objects.Machine.Index u) (key : Key) : Result (Member p u) := do
  match found : p.findProc? key.1, parsed : table.resolve key.2 with
  | some q,some w =>
    if ok : Machine.layout q w ∧ Typing.body q ∧ q.decl.callback.isNone then
      let decl ← (Machine.types p.records q w).mapError (·.reason)
      return ⟨key,q,Native.callViews q,found,w,by rw [← table.exact]; exact parsed,ok.1,decl.down,← protect q,Partition.discover q (Machine.scope q p.records w),ok.2.1,ok.2.2⟩
    else throw s!"{key.1}: C worker entry or local declarations differ"
  | _,_ => throw s!"missing worker {key.1} ({key.2})"

def Member.children (f : Member p u) :=
  f.proc.code.toList.zipIdx.filterMap fun (ins,pc) => do
    let .step (.call name ..) .. := ins | none
    let .call site _ ← C.Objects.Group.lookup f.worker (C.label pc) | none
    return (name,site.symbol)

def members (p : Checked) (u : C.TranslationUnit) (root : Key) :=
  let get := member p u (C.Objects.Machine.Index.prepare u)
  collectFromRoots [root] get (·.map Member.children) (·.toOption.toList)

/-- A descriptor can reach a typed opening in a nested call. The
    common requirement is the alignment of each opened element. -/
def alignments (all : List (Member p u)) : Machine.Requirements :=
  ⟨all.flatMap (fun f => f.proc.code.toList.filterMap Machine.alignment),
   all.head?.elim [] (fun f => Machine.borrowed f.proc)⟩

def Member.scope (f : Member p u) (required : Machine.Requirements) : Scope :=
  {Machine.scope f.proc p.records f.worker with alignments := required}

def literal (ctx : Scope) (slot : Nat) (w : CallWindow) : Option C.Views.Call.Window := do
  return ⟨←ctx.home slot,←ctx.words.arg w.start,←ctx.words.arg w.count⟩

def route (ctx : Scope) (a : Argument) : Route :=
  ⟨a.slot,a.writes,a.window.bind (fun w => literal ctx a.slot w.1)⟩

def tests (ctx : Scope) (a : Argument) :=
  if a.window.any Prod.snd then (route ctx a).window.elim [] C.Views.Call.Window.tests else []

def availableWindow (ctx : Scope) (a : Argument) :=
  a.window.all (fun (w,_) => ctx.kind a.slot == .view 1 && (literal ctx a.slot w).isSome)

variable {p : Checked} {u : C.TranslationUnit}
variable (caller callee : Member p u) (required : Machine.Requirements)

private abbrev accepts (source target : Scope) (formals : List Slot) (j : Nat) (a : Argument) :=
  source.kind a.slot = target.kind j ∧ a.slot < source.vars.length ∧
    availableWindow source a ∧ (a.writes = false → (formals[j]?).any (·.live))

def fits (j : Nat) (a : Argument) :=
  accepts (caller.scope required) (callee.scope required) callee.proc.decl.args j a

instance : Decidable (fits caller callee required j a) := by unfold fits; infer_instance

def demands (callee : Member p u) (xs : List Nat) (plan : List Argument) :=
  (Transfers.demands xs plan).map (callee.key.1,·)

/-- Typed calls, including vacant and editable slots. The
    body graph certifies that every unaddressed slot returned by
    the model still has its original physical value. -/
structure Edge (site : Invocation) (xs : List Nat) (ws : List CallWindow) (yes no : Nat) where
  called : site.symbol = callee.key.2
  success : site.yes = C.label yes
  failure : site.no = C.label no
  refused : site.refusal = C.label no
  plan : List Argument
  preflight : site.tests = plan.flatMap (tests (caller.scope required))
  input : Transfers.Layout xs ws plan
  retention : Transfers.Retention p (demands callee xs plan)
  routes : C.Objects.Group.routes caller.worker.worker.vars callee.worker.worker.params site = some (plan.map (route (caller.scope required)))
  arity : xs.length = callee.proc.decl.args.length
  propagates : callee.worker.signed → caller.worker.signed
  kinds : ∀ pair ∈ plan.zipIdx, fits caller callee required pair.2 pair.1

def edge (site : Invocation) (xs : List Nat) (ws : List CallWindow) (y n : Nat) : Result (Edge caller callee required site xs ws y n) := do
  if h : site.symbol = callee.key.2 ∧ site.yes = C.label y ∧ site.no = C.label n ∧ xs.length = callee.proc.decl.args.length ∧
      (callee.worker.signed → caller.worker.signed) then
    let values := callee.worker.worker.params.zipIdx.filterMap fun (v,i) => if v.pointer && C.Objects.Group.restores v then none else some i
    match made : arguments (Transfers.sourceType caller.proc) caller.callViews values callee.proc.decl.args xs ws with
    | .error why => throw why
    | .ok plan =>
      let arity := h.2.2.2.1
      let source := caller.scope required
      let target := callee.scope required
      if routed : site.refusal = C.label n ∧ site.tests = plan.flatMap (tests source) ∧
          C.Objects.Group.routes source.vars callee.worker.worker.params site = some (plan.map (route source)) ∧
          ∀ pair ∈ plan.zipIdx, accepts source target callee.proc.decl.args pair.2 pair.1 then
        match cert : reachableFromRoots (demands callee xs plan) (Transfers.children p) with
        | .error why => throw why
        | .ok claims => return ⟨h.1,h.2.1,h.2.2.1,routed.1,plan,routed.2.1,
          (Transfers.layout made arity).1,⟨claims,cert⟩,routed.2.2.1,arity,h.2.2.2.2,routed.2.2.2⟩
      else throw "different argument cells, modes or window checks"
  else throw "different callee, arity or return labels"

abbrev Edge.destinations {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs ws y n) :=
  e.plan.map (route (f.scope req))

def Edge.permits {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs ws y n) (pc : Nat) :=
  available (f.scope req) (guards f.anchors pc) e.plan ∧
    (∀ ok : Bool, guards f.anchors pc ⊆ guards f.anchors (if ok then y else n)) ∧ Partition.outside f.aliases pc y n

instance {f g : Member p u} {inv : C.Objects.Group.Invocation} {e : Edge f g req inv xs ws y n} : Decidable (e.permits pc) := by
  unfold Edge.permits; infer_instance

end Vive.Core.Native.ObjectC.Group
