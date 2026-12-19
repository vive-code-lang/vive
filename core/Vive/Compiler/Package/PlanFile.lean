-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerControls
import Vive.Core.IR.TypeTraversal
import Vive.Compiler.Package.Plan
import Vive.JsonOutput

/-! Transport complete, ordered native recipes with shared record and worker definitions. -/
namespace Vive.Compiler.Package
open Lean Core

/-- Link only the workers called by the emitted code. A helper reached
    exclusively through a completed table is still a build dependency. -/
private def Recipe.linkBodies (r : Recipe) (bodies : List Body) : List Body := Id.run do
  unless r.rowImages.any (·.2.complete) && bodies.any (·.decl.nativeLeaf matches some (.linked _)) do return bodies
  let tables := Std.HashSet.ofList (r.rowImages.filterMap fun (n,t) => if t.complete then some n else none)
  let index := Analysis.toMap bodies fun b => (b.decl.name,b)
  let residents := Std.HashMap.ofList r.residents
  let edges := fun n => index[n]?.elim [] (·.dependencies residents)
  let .ok live := r.runtimeMembers tables.contains edges | return bodies
  return bodies.filter (live.contains ·.decl.name)

/-- Even an argument absent from the stored fields contributes to a product's C name. -/
private def Recipe.productNames (r : Recipe) : List String := Id.run do
  let names := r.records.map Record.name
  unless r.records.any (!·.params.isEmpty) do return names
  let add := Ty.foldNamed (fun (acc : Std.HashSet String) name _ => acc.insert name)
  let mut used := Std.HashSet.ofList names
  for bodies in [r.bodies,r.inlineBodies] do
    for b in bodies do
      for s in b.decl.slots do used := add used s.ty
  for d in r.records do
    for f in d.fields do used := add used f.ty
    for (_,slots) in d.vtable do
      for (t,_) in slots do used := add used t
  return used.toList.mergeSort

/-- Definitions available while computing this object, including its
    initializer graph and bodies already substituted in a caller. A linked
    signature supplies an ABI and checked facts. -/
private def Recipe.definitions (r : Recipe) : List String :=
  let init := (r.initializers?.map Initializers.bodies).getD []
  let names := (r.bodies ++ r.inlineBodies ++ init).filterMap fun b =>
    if b.decl.nativeLeaf matches some (.linked _) then none else some b.decl.name
  Analysis.unique (r.imports ++ names)

def Recipe.summary (r : Recipe) : Json := Id.run do
  let mut calls : Std.HashSet String := {}
  -- A scope can stop entry preflight while a local worker still calls
  -- providers that must preserve its default controls.
  let mut strict := r.flags.testBit 1
  let mut scope := r.symbol.startsWith StorageProvider.effectPrefix
  let mut fpCalls : Std.HashSet String := {}
  for bodies in [r.bodies,r.inlineBodies] do
    for body in r.linkBodies bodies do
      strict := strict || body.decl.foreignMode.establishesDefault
      scope := scope || body.decl.foreignMode.scopesControls
      if let some (.linked w) := body.decl.nativeLeaf then
        calls := calls.insert w.symbol
        if Native.inheritedControls w.toLinkedWorker then fpCalls := fpCalls.insert w.symbol
  -- Both the compiled and inline layouts can select providers from this inventory.
  for record in r.records do
    if let some d := record.disposer then
      if (StorageProvider.worker? d).isSome then calls := calls.insert (StorageProvider.symbol d)
  let storage := (r.records.filter StorageProvider.host).map Record.origin
  let products := r.records.filter Record.reprC
  let out := Json.mkObj [
    ("productSources",toJson (Std.HashSet.ofList (products.map Record.origin)).toList),
    ("products",toJson r.productNames),
    ("symbol",toJson r.symbol), ("root",toJson r.root), ("host",toJson (r.host && !r.symbol.startsWith StorageProvider.cleanupPrefix)),
    ("runtime",toJson r.runtime), ("imports",toJson r.imports), ("definitions",toJson r.definitions), ("states",toJson r.stateTypes),
    ("foreign",toJson (providerOrigins r.bodies storage)), ("inlineForeign",toJson (providerOrigins r.inlineBodies)),
    ("strict",toJson strict), ("fpWorker",toJson (!r.host && !r.flags.testBit 1 && r.flags.testBit 4)),
    ("fpCalls",toJson fpCalls.toList.mergeSort), ("calls",toJson calls.toList.mergeSort)]
  -- A threaded adapter can deliver cancellation on return, even when
  -- the released value reaches its caller through separately built objects.
  let out := if r.symbol.startsWith StorageProvider.cleanupPrefix && r.flags.testBit 2
    then out.setObjVal! "threadedCleanup" (.bool true) else out
  let out := if scope || (strict && r.flags.testBit 4)
    then out.setObjVal! "controlScope" (.bool true) else out
  if r.rowImages.isEmpty then return out
  let candidates := Std.HashSet.ofList <| r.bodies.filterMap fun b =>
    if b.decl.tabulate.isSome && b.decl.nativeLeaf.isNone then some b.decl.name else none
  let rows := r.rowImages.map fun (n,image) =>
    Json.arr #[toJson (image.symbol n), toJson (candidates.contains n), toJson (!r.inlineBodies.isEmpty)]
  return out.setObjVal! "rows" (toJson rows)

namespace PlanFile

/-- Only records and worker bodies are repeated across many recipes. -/
inductive Term where
  | record (r : Record)
  | worker (b : Body)

def Term.text (x : Term) := JsonOutput.document <| match x with
  | .record r => toJson r
  | .worker b => toJson b

inductive Term.Kind where
  | record | definition | linked
  deriving BEq, Hashable

/-- A local definition, including a native leaf, may have the same
    name as a linked worker. Only identical encodings share an index. -/
def Term.key : Term → String × Term.Kind
  | .record r => (r.name, .record)
  | .worker b =>
    (b.decl.name, if b.decl.nativeLeaf matches some (.linked _) then .linked else .definition)

def sameText (render : α → String) (a b : α) : Bool :=
  withPtrEq a b (fun _ => render a == render b) (by intro h; simp [h])

/-- Recipes can reuse a worker directly or pack a fresh body around
    the same declaration and code. Check for sharing at both levels. -/
def Term.same : Term → Term → Bool
  | .record r, .record s => sameText (fun x => Term.text (.record x)) r s
  | .worker a, .worker b =>
    withPtrEq a b (fun _ =>
      decide (a.toSavedFrame = b.toSavedFrame) &&
      sameText (fun d => Term.text (.worker {a with decl := d})) a.decl b.decl &&
      sameText (fun c => Term.text (.worker {b with code := c})) a.code b.code)
      (by intro eq; subst b; simp [sameText, withPtrEq])
  | _, _ => false

structure State where
  terms : Array Term := #[]
  index : Std.HashMap (String × Term.Kind) Nat := {}

def State.find? (s : State) (x : Term) : Option Nat := do
  let i ← s.index[x.key]?
  let old ← s.terms[i]?
  guard (x.same old)
  return i

def State.intern (s : State) (x : Term) : State × Nat :=
  match s.find? x with
  | some i => (s, i)
  | none =>
    let ⟨terms,index⟩ := s
    let i := terms.size
    (⟨terms.push x, index.insert x.key i⟩, i)

def State.collect (s : State) (results : Array Nat) : List Term → State × Array Nat
  | [] => (s, results)
  | x :: xs =>
    let (next, i) := s.intern x
    next.collect (results.push i) xs

structure Row where
  parts : Array String
  header : String
  records : Array Nat
  bodies : Array Nat

def Row.line (r : Row) : String :=
  JsonOutput.document (.arr #[.str r.header,toJson r.records,toJson r.bodies])

def header (r : Recipe) : String :=
  JsonOutput.document <| match toJson {r with records := [], bodies := []} with
  | .obj fields => .obj ((fields.erase compare "records").erase compare "bodies")
  | j => j

/-- Retain references to the original objects, encoding only the new suffix. -/
def encode (t : State) (r : Recipe) : State × Row :=
  let first := t.terms.size
  let (t, records) := t.collect #[] (r.records.map Term.record)
  let (t, bodies) := t.collect #[] (r.bodies.map Term.worker)
  (t, ⟨(t.terms.extract first t.terms.size).map Term.text, header r, records, bodies⟩)

end PlanFile

/-- Stream each recipe's new parts before the header that refers to them. -/
def PlanFile.writeRows (headers parts : IO.FS.Handle) (rows : List Recipe)
    (state : PlanFile.State) (units : Array Json) : IO (Array Json × Array String) := do
  match rows with
  | [] => return (units, state.terms.map (fun t => t.key.1))
  | r :: rs =>
    let (next,row) := PlanFile.encode state r
    row.parts.forM parts.putStrLn
    headers.putStrLn row.line
    PlanFile.writeRows headers parts rs next (units.push r.summary)

def publishPlan (output : String) (plan : LinkPlan) : IO Json := do
  let (units, keys) ← IO.FS.withFile (output ++ ".recipes") .write fun headers =>
    IO.FS.withFile (output ++ ".parts") .write fun parts =>
      PlanFile.writeRows headers parts plan.units {} #[]
  let summary := (toJson {plan with units := []}).setObjVal! "units" (.arr units)
  return summary.setObjVal! "termNames" (toJson keys)

end Vive.Compiler.Package
