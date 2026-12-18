-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.C.Objects.Group.Program
import Vive.Core.Native.ObjectC.Machine.Declarations
import Vive.Core.Native.ObjectC.Group.Protection
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Typing.Rules

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Code)
open C.Objects.Group (Statement Route)
open C.Objects.Group (Invocation)
open Analysis.Reachable

abbrev Key := String × String

/-- The parsed C worker and its checked frame, shared by call-site and whole-worker proofs. -/
structure WorkerLayout (p : Checked) (u : C.TranslationUnit) where
  key : Key
  proc : CheckedProc
  callViews : Thunk (Std.HashSet Nat)
  found : p.findProc? key.1 = some proc
  worker : Code
  parsed : C.Objects.Machine.parse u key.2 = some worker
  layout : Machine.layout proc worker
  body : Typing.body proc
  callback : proc.decl.callback.isNone

def readLayout (p : Checked) (table : C.Objects.Machine.Index u) (key : Key) : Result (WorkerLayout p u) :=
  match found : p.findProc? key.1, parsed : table.resolve key.2 with
  | some q,some w =>
    if ok : Machine.layout q w ∧ Typing.body q ∧ q.decl.callback.isNone then
      .ok ⟨key,q,Native.callViews q,found,w,by rw [← table.exact]; exact parsed,ok.1,ok.2.1,ok.2.2⟩
    else .error s!"{key.1}: C worker entry or local declarations differ"
  | _,_ => .error s!"missing worker {key.1} ({key.2})"

/-- A complete worker needs a physical interpretation of every slot. -/
structure Member (p : Checked) (u : C.TranslationUnit) extends WorkerLayout p u where
  types : Machine.Declared p.records proc worker (C.Mapped.Body.products u.declarations)
  anchors : Plan
  aliases : Partition.Plan
  scopes : {read // read = fun req => Machine.scope proc p.records worker req p}

def member (p : Checked) (u : C.TranslationUnit) (table : C.Objects.Machine.Index u)
    (defs : Thunk C.Mapped.Body.Products) (same : defs.get = C.Mapped.Body.products u.declarations)
    (key : Key) : Result (Member p u) := do
  let f ← readLayout p table key
  let decl ← (Machine.types p.records f.proc f.worker defs).mapError (·.reason)
  let scopes := Machine.scopes f.proc p f.worker
  let aliases := Partition.discover f.proc (scopes.val ⟨[],[],[]⟩)
  return ⟨f,same ▸ decl.down,protect f.proc aliases,aliases,scopes⟩

def Member.children (f : Member p u) :=
  Analysis.Indexed.filterMapArray f.proc.code fun pc ins => do
    let .step (.call name ..) .. := ins | none
    let .call site _ ← C.Objects.Group.lookup f.worker (C.label pc) | none
    return (name,site.symbol)

def members (p : Checked) (u : C.TranslationUnit) (root : Key) (table : C.Objects.Machine.Index u) :=
  let defs := Thunk.mk fun _ => C.Mapped.Body.products u.declarations
  let get := member p u table defs rfl
  collectFromRoots [root] get (·.map Member.children) (·.toOption.toList)

/-- A descriptor can reach a typed opening in a nested call. The
    common requirement is the alignment of each opened element. -/
def alignments (all : List (Member p u)) : Machine.Requirements :=
  Machine.requirements (all.flatMap fun f => f.proc.code.toList.filterMap Machine.alignment)
    (all.head?.elim [] (·.proc.decl.args))

/-- Keep the declared value visible to proofs and execute its stored equal value. -/
abbrev cached {value : α} (_held : {read // read = value}) : α := value

@[inline] private def stored {value : α} (held : {read // read = value}) : α := held.val

@[csimp] private theorem cached_eq : @cached = @stored := by
  funext α value held
  exact held.property.symm

def Member.scope (f : Member p u) (required : Machine.Requirements) : Scope :=
  cached f.scopes required

def literal (ctx : Scope) (slot : Nat) (w : CallWindow) : Option C.Views.Call.Window := do
  return ⟨←ctx.home slot,←ctx.words.arg w.start,←ctx.words.arg w.count,w.stride⟩

def route (ctx : Scope) (a : Argument) : Route :=
  ⟨a.slot,a.writes,a.window.bind (fun w => literal ctx a.slot w.1)⟩

def tests (ctx : Scope) (a : Argument) :=
  if a.window.any Prod.snd then (route ctx a).window.elim [] C.Views.Call.Window.tests else []

def availableWindow (ctx : Scope) (a : Argument) :=
  a.window.all (fun (w,_) => ctx.kind a.slot == .view w.stride && (literal ctx a.slot w).isSome)

def accepts (src dst : Scope) (args : List Slot) (j : Nat) (a : Argument) :=
  src.kind a.slot = dst.kind j ∧ a.slot < src.vars.length ∧
    availableWindow src a ∧ (a.writes = false → (args[j]?).any (·.live))

instance : Decidable (accepts src dst args j a) := by unfold accepts; infer_instance

variable {p : Checked} {u : C.TranslationUnit}
variable (caller callee : Member p u) (required : Machine.Requirements)

abbrev fits := accepts (caller.scope required) (callee.scope required) callee.proc.decl.args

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
    let values := Analysis.Indexed.filterMap callee.worker.worker.params fun i v =>
      if v.pointer && C.Objects.Group.restores v then none else some i
    match made : arguments (Transfers.sourceType caller.proc) caller.callViews values callee.proc.decl.args xs ws with
    | .error why => throw why
    | .ok plan =>
      let arity := h.2.2.2.1
      let src := caller.scope required
      let dst := callee.scope required
      if routed : site.refusal = C.label n ∧ site.tests = plan.flatMap (tests src) ∧
          C.Objects.Group.routes src.vars callee.worker.worker.params site = some (plan.map (route src)) ∧
          ∀ pair ∈ plan.zipIdx, accepts src dst callee.proc.decl.args pair.2 pair.1 then
        let kept ← Transfers.Retention.inspect p (demands callee xs plan)
        return ⟨h.1,h.2.1,h.2.2.1,routed.1,plan,routed.2.1,
          (Transfers.layout made arity).1,kept,routed.2.2.1,arity,h.2.2.2.2,routed.2.2.2⟩
      else throw "different argument cells, modes or window checks"
  else throw "different callee, arity or return labels"

abbrev Edge.destinations {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs ws y n) :=
  e.plan.map (route (f.scope req))

/-- A restored slot can acquire a new loan. A refused window may
    bypass the callee, so that edge must also preserve prior demand. -/
def Edge.grants {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs ws y n)
    (ok : Bool) (i : Nat) :=
  (ok || ws.isEmpty) && (e.plan.any fun a => a.slot == i && a.writes)

def Edge.permits {f g : Member p u} {inv : C.Objects.Group.Invocation} (e : Edge f g req inv xs ws y n) (pc : Nat) :=
  available (f.scope req) (guards f.anchors pc) e.plan (g.scope req) g.anchors ∧
    (∀ ok : Bool, carries f.anchors pc (if ok then y else n) (guards f.anchors pc) (e.grants ok)) ∧ Partition.outside f.aliases pc y n ∧
    receives (f.scope req) f.anchors g.anchors pc y n e.plan g.proc.code

instance {f g : Member p u} {inv : C.Objects.Group.Invocation} {e : Edge f g req inv xs ws y n} : Decidable (e.permits pc) := by
  unfold Edge.permits; infer_instance

end Vive.Core.Native.ObjectC.Group
