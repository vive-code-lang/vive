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
      return ⟨key,q,found,w,by rw [← table.exact]; exact parsed,ok.1,decl.down,← protect q,Partition.discover q (Machine.scope q p.records w),ok.2.1,ok.2.2⟩
    else throw s!"{key.1}: C worker entry or local declarations differ"
  | _,_ => throw s!"missing worker {key.1} ({key.2})"

def Member.children (f : Member p u) :=
  f.proc.code.toList.zipIdx.filterMap fun (ins,pc) => do
    let .step (.call name ..) .. := ins | none
    let .call site _ ← C.Objects.Group.lookup f.worker (C.label pc) | none
    return (name,site.symbol)

def members (p : Checked) (u : C.TranslationUnit) (root : Key) := do
  let get := member p u (C.Objects.Machine.Index.prepare u)
  let keys ← reachableFromRoots [root] (fun k => (get k).map Member.children)
  keys.mapM get

/-- A descriptor can reach a typed opening in a nested call. The
    common requirement is the alignment of each opened element. -/
def alignments (all : List (Member p u)) :=
  all.flatMap (fun f => f.proc.code.toList.filterMap Machine.alignment)

def Member.scope (f : Member p u) (required : List Nat) : Scope :=
  {Machine.scope f.proc p.records f.worker with alignments := required}

def route (a : Argument) : Route := ⟨a.slot,a.writes⟩

variable {p : Checked} {u : C.TranslationUnit}
variable (caller callee : Member p u) (required : List Nat)

def fits (j : Nat) (a : Argument) :=
  (caller.scope required).kind a.slot = (callee.scope required).kind j ∧
    a.slot < caller.worker.worker.vars.length ∧
    (a.writes = false → (callee.proc.decl.args[j]?).any (·.live))

instance : Decidable (fits caller callee required j a) := by unfold fits; infer_instance

def demands (callee : Member p u) (xs : List Nat) (plan : List Argument) :=
  (Transfers.demands xs plan).map (callee.key.1,·)

/-- Direct typed calls, including vacant and editable slots. The
    body graph certifies that every unaddressed slot returned by
    the model still has its original physical value. -/
structure Edge (site : Invocation) (xs : List Nat) (yes no : Nat) where
  called : site.symbol = callee.key.2
  success : site.yes = C.label yes
  failure : site.no = C.label no
  plan : List Argument
  input : Transfers.Layout xs [] plan
  retention : Transfers.Retention p (demands callee xs plan)
  routes : C.Objects.Group.routes caller.worker.worker.vars callee.worker.worker.params site = some (plan.map route)
  arity : xs.length = callee.proc.decl.args.length
  propagates : callee.worker.signed → caller.worker.signed
  kinds : ∀ pair ∈ plan.zipIdx, fits caller callee required pair.2 pair.1

def edge (site : Invocation) (xs : List Nat) (y n : Nat) : Result (Edge caller callee required site xs y n) := do
  if h : site.symbol = callee.key.2 ∧ site.yes = C.label y ∧ site.no = C.label n ∧ xs.length = callee.proc.decl.args.length ∧
      (callee.worker.signed → caller.worker.signed) then
    let source (i : Nat) := match caller.proc.decl.slots[i]? with | some s => .ok s.ty | _ => .error "missing slot"
    let values := callee.worker.worker.params.zipIdx.filterMap fun (v,i) => if v.pointer then none else some i
    match made : arguments source values callee.proc.decl.args xs [] with
    | .error why => throw why
    | .ok plan =>
      let arity := h.2.2.2.1
      if routed : C.Objects.Group.routes caller.worker.worker.vars callee.worker.worker.params site = some (plan.map route) ∧
          ∀ pair ∈ plan.zipIdx, fits caller callee required pair.2 pair.1 then
        match cert : reachableFromRoots (demands callee xs plan) (Transfers.children p) with
        | .error why => throw why
        | .ok claims => return ⟨h.1,h.2.1,h.2.2.1,plan,(Transfers.layout made arity).1,⟨claims,cert⟩,routed.1,arity,h.2.2.2.2,routed.2⟩
      else throw "different argument cells or passing modes"
  else throw "different callee, arity or return labels"

def Edge.permits {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs y n) (pc : Nat) :=
  available (f.scope req) (guards f.anchors pc) e.plan ∧
    (∀ ok : Bool, guards f.anchors pc ⊆ guards f.anchors (if ok then y else n)) ∧ Partition.outside f.aliases pc y n

instance {f g : Member p u} {inv : C.Objects.Group.Invocation} {e : Edge f g req inv xs y n} : Decidable (e.permits pc) := by
  unfold Edge.permits; infer_instance

end Vive.Core.Native.ObjectC.Group
