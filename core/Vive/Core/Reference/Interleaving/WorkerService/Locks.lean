-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Shared.Port
import Vive.Core.Reference.Interleaving.Waiting.Protocol

/-! # Checking a lock discipline through recursive calls

    An actor can hold one lock at a time. It launches and completes
    a worker without holding a lock. A call inherits its actor's
    lock state, and an ordinary return publishes the resulting
    lock state to its continuation. The reader propagates finite
    facts until their set stabilizes and checks the closure. -/
namespace Vive.Core.Reference.Interleaving.WorkerService.Locks
open Provider.Shared (port?)

inductive Fact where
  | worker (name : String)
  | site (name : String) (entry : Bool) (pc : Nat) (held : Bool)
  | returns (name : String) (entry status held : Bool)
  deriving DecidableEq, Hashable, Repr

abbrev Table := _root_.Std.HashSet Fact

abbrev Point := Nat → Bool → Fact

inductive Kind where
  | acquire | release | immediate
  deriving DecidableEq

def kind (d : Proc) : Option Kind :=
  match d.providerEffect.map Effects.Provider.wait with
  | some .lock => some .acquire
  | some .unlock => some .release
  | some .immediate | some .newLock => some .immediate
  | _ => none

def Kind.allowed (k : Kind) (held : Bool) :=
  match k with
  | .acquire => !held
  | .release => held
  | .immediate => true

def Kind.after (k : Kind) (held ok : Bool) :=
  match k with
  | .acquire => held || ok
  | .release => held && !ok
  | .immediate => held

def native (point : Point) (held : Bool) (q : CheckedProc) (y n : Nat) : Result (List Fact) :=
  match kind q.decl with
  | none => .error s!"{q.decl.sourceName} has no supported lock interaction"
  | some k => if k.allowed held then .ok [point y (k.after held true), point n (k.after held false)]
      else .error s!"{q.decl.sourceName} called with held={held}"

def continuations (tab : Table) (point : Point) (callee : String) (held : Bool) (y n : Nat) :=
  [false,true].flatMap fun tag => [false,true].filterMap fun after =>
    if tab.contains (.returns callee held tag after) then some (point (if tag then y else n) after) else none

def target (tab : Table) (point : Point) (held : Bool) (q : CheckedProc) (y n : Nat) : Result (List Fact) :=
  if q.decl.nativeLeaf.isSome then native point held q y n else
    .ok (.site q.decl.name held 0 held :: continuations tab point q.decl.name held y n)

def call (tab : Table) (point : Point) (held : Bool) (q : CheckedProc) (windows : List CallWindow) (y n : Nat) : Result (List Fact) := do
  let edges ← target tab point held q y n
  return if windows.isEmpty then edges else point n held :: edges

def fork (point : Point) (f : Parallel.Site) : List Fact :=
  [.worker f.left.name, .worker f.right.name, point f.leftPC false, point f.both false,point f.leftOnly false,
    point f.rightOnly false,point f.neither false, point f.unstarted false]

def instruction (p : Checked) (tab : Table) (q : CheckedProc) (entry : Bool) (pc : Nat) (held : Bool) (ins : Instr) :
    Result (List Fact) := do
  let point := Fact.site q.decl.name entry
  match ins with
  | .jump next => return [point next held]
  | .ret ok => return [.returns q.decl.name entry ok held]
  | .fault => if held then throw "fault with a held lock" else return []
  | .step .joinStart .. =>
    if held then throw "launch with a held lock"
    return fork point (← Parallel.site q pc)
  | .step (.call name _ _ ws) y n => call tab point held (← p.procedure name) ws y n
  | .step _ y n => return [point y held,point n held]

def infer (p : Checked) (tab : Table) (fact : Fact) : Result (List Fact) :=
  match fact with
  | .worker name =>
    if tab.contains (.returns name false true true) || tab.contains (.returns name false false true)
    then .error s!"{name} can return while holding a lock"
    else .ok [.site name false 0 false]
  | .returns .. => .ok []
  | .site name entry pc held => do
    let q ← p.procedure name
    let some op := q.code[pc]? | return []
    instruction p tab q entry pc held op

partial def reach (p : Checked) (tab : Table) : Result Table := do
  let mut next := tab
  for fact in tab.toList do
    let edges ← (infer p next fact).mapError fun why => s!"{reprStr fact}: {why}"
    for edge in edges do next := next.insert edge
  if next.size == tab.size then return next
  reach p next

def closed (p : Checked) (tab : Table) :=
  tab.toList.all fun fact => (infer p tab fact).toOption.any fun edges => edges.all tab.contains

structure Certificate (p : Checked) (name : String) where
  facts : Table
  start : facts.contains (.worker name)
  verified : closed p facts
  waits : p.procs.all Waiting.nonblocking

def check (p : Checked) (name : String) : Result (Certificate p name) := do
  if waits : p.procs.all Waiting.nonblocking then
    let table ← reach p (({} : Table).insert (.worker name))
    if ok : table.contains (.worker name) ∧ closed p table then return ⟨table,ok.1,ok.2,waits⟩
    throw "incomplete lock-state table"
  throw "worker can wait on a built-in protocol"

def ported (d : Proc) :=
  match kind d with
  | some .acquire | some .release => (port? d).isSome
  | _ => true

def covered (p : Checked) := p.procs.all (fun q => ported q.decl)

end Vive.Core.Reference.Interleaving.WorkerService.Locks
