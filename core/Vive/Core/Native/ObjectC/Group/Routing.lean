-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Program
import Vive.Core.Native.ObjectC.Machine.Image
import Vive.Core.Native.ObjectC.Machine.Declarations
import Vive.Core.Native.Transfers.Retention

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Code)
open C.Objects.Group (Statement Route)
open C.Scalar (Invocation)
open Analysis.Reachable

abbrev Key := String × String

def needs (w : C.Objects.Machine.Code) (pc : Nat) :=
  match C.Objects.Group.lookup w (C.label pc) with
  | some (.local_ b) => b.needs
  | _ => none

structure Member (p : Checked) (u : C.TranslationUnit) where
  key : Key
  proc : CheckedProc
  found : p.findProc? key.1 = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u key.2 = some worker
  layout : Machine.layout proc worker
  types : Machine.Declared p.records proc worker
  start : needs worker 0 = none
  body : Typing.body proc
  callback : proc.decl.callback.isNone

def member (p : Checked) (u : C.TranslationUnit) (key : Key) : Result (Member p u) := do
  match found : p.findProc? key.1, parsed : C.Objects.Machine.parse u key.2 with
  | some q,some w =>
    if ok : Machine.layout q w ∧ needs w 0 = none ∧ Typing.body q ∧ q.decl.callback.isNone then
      let decl ← (Machine.types p.records q w).mapError (·.reason)
      return ⟨key,q,found,w,parsed,ok.1,decl.down,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    else throw s!"{key.1}: C worker entry or local declarations differ"
  | _,_ => throw s!"missing worker {key.1} ({key.2})"

def Member.children (f : Member p u) :=
  f.proc.code.toList.zipIdx.filterMap fun (ins,pc) => do
    let .step (.call name ..) .. := ins | none
    let .call site ← C.Objects.Group.lookup f.worker (C.label pc) | none
    return (name,site.symbol)

def members (p : Checked) (u : C.TranslationUnit) (root : Key) := do
  let get := member p u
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
  returns : needs caller.worker yes = none ∧ needs caller.worker no = none
  called : site.symbol = callee.key.2
  success : site.yes = C.label yes
  failure : site.no = C.label no
  plan : List Argument
  input : Transfers.Layout xs [] plan
  retention : Transfers.Retention p (demands callee xs plan)
  routes : C.Objects.Group.routes caller.worker.worker.vars callee.worker.worker.params site = some (plan.map route)
  arity : xs.length = callee.proc.decl.args.length
  kinds : ∀ pair ∈ plan.zipIdx, fits caller callee required pair.2 pair.1

def edge (site : Invocation) (xs : List Nat) (y n : Nat) : Result (Edge caller callee required site xs y n) := do
  if next : needs caller.worker y = none ∧ needs caller.worker n = none then
   if h : site.symbol = callee.key.2 ∧ site.yes = C.label y ∧ site.no = C.label n ∧ xs.length = callee.proc.decl.args.length then
    let source (i : Nat) := match caller.proc.decl.slots[i]? with | some s => .ok s.ty | _ => .error "missing slot"
    let values := callee.worker.worker.params.zipIdx.filterMap fun (v,i) => if v.pointer then none else some i
    match made : arguments source values callee.proc.decl.args xs [] with
    | .error why => throw why
    | .ok plan =>
      let arity := h.2.2.2
      if routed : C.Objects.Group.routes caller.worker.worker.vars callee.worker.worker.params site = some (plan.map route) ∧
          ∀ pair ∈ plan.zipIdx, fits caller callee required pair.2 pair.1 then
        match cert : reachableFromRoots (demands callee xs plan) (Transfers.children p) with
        | .error why => throw why
        | .ok claims => return ⟨next,h.1,h.2.1,h.2.2.1,plan,(Transfers.layout made arity).1,⟨claims,cert⟩,routed.1,arity,routed.2⟩
      else throw "different argument cells or passing modes"
   else throw "different callee, arity or return labels"
  else throw "a resumed call uses an unverified local reference"

end Vive.Core.Native.ObjectC.Group
