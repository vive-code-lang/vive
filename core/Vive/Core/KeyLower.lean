import Vive.Core.KeyLower.Concrete
import Vive.Core.KeyLower.Requests

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Core

open KeyLower (concreteInstances)

/-- A selected graph and its source instances paired with concrete symbols
    in discovery order. A reused graph keeps its source names and has no pairs. -/
abbrev NamedGraph := Checked × InstanceNames.Rows

/-- Keep the workers reached after deriving key operations. Restore the
    lexical visibility of their source declarations. -/
def KeyLower.ConcreteImage.prune (image : KeyLower.ConcreteImage) (checked : Checked)
    (entry : String) (otherRoots : List String) : Result Checked := do
  let extras := otherRoots.filterMap fun n => (image.symbols.lookup ⟨n,[]⟩).map fun s => (⟨s,[]⟩ : ProcInstance)
  let reader := checked.instanceReader
  let used ← reader.instancesFrom (⟨entry,[]⟩ :: extras)
  let procs ← used.mapM (reader.procedure ·.name)
  let procs := if image.privateNames.isEmpty then procs else procs.map fun proc =>
    if image.privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
  return {checked with procs}

def KeyLower.lowerInstances (p : Checked) (entry : String) (all : List ProcInstance)
    (otherRoots : List String := []) (lookup : SourceLookup p := .indexed p) :
    Result NamedGraph := do
  let requests ← KeyLower.requests p all lookup
  let image ← KeyLower.ConcreteImage.build p entry all requests lookup
  let named := image.named
  let keyName := image.keyName
  let checked ← image.recheck
  let checked := if p.residentEdits.isEmpty then checked else
    {checked with residentEdits := named.filterMap fun (inst, symbol) => do
      let edit ← p.residentEdits.lookup inst.name
      -- The generated worker forwards its own type arguments to the callback.
      let callback ← (p.selectMethod {inst with name := edit.target}).toOption
      let target ← image.symbols.lookup callback
      return (symbol, {edit with target})}
  -- Borrowed key operations can run while an unrelated resource is unsettled.
  -- Each checked expansion must preserve that non-faulting effect.
  let readOps := requests.filterMap fun (kind,t) =>
    if kind.isBorrowedOp then some (keyName kind t) else none
  if !readOps.isEmpty then
    let faulty ← checked.faultingProcs
    for op in readOps do
      if faulty.contains op then throw "borrowed key operation can fault"
  return (← image.prune checked entry otherRoots, named)

/-- Reuse every selected source body or specialize and check the whole link. -/
def KeyLower.selectInstances (p : Checked) (lookup : SourceLookup p)
    (reuse : CheckedProc → Bool) (all : List ProcInstance) (entry : String) (others : List String := []) :
    Result NamedGraph := do
  if let some graph ← sourceGraphWith p lookup.val reuse all then return (graph,[])
  lowerInstances p entry all others lookup

/-- Tables can run ordinary checked bodies after optimization, even if an
    instruction became unreachable. Rechecking their source would lose those edits. -/
def lowerKeys (p : Checked) (entry : String) (keepConcrete := false) : Result Checked := do
  let all ← concreteInstances p entry
  let graph ← if keepConcrete then do
      match ← KeyLower.sourceBodies p.instanceReader.procedure (KeyLower.ordinaryCode p) all [] with
      | some procs => pure ({p with procs}, [])
      | none => KeyLower.lowerInstances p entry all
    else KeyLower.lowerInstances p entry all
  return graph.1

/-- Check the source once. A closed graph of ordinary concrete procedures
    keeps its lexical identities, checked slots, PCs and unwind lists when
    every instruction survives specialization. Discovery orders its workers. -/
def Checked.reachableNamed (p : Checked) (entry : String) : Result NamedGraph := do
  let reader := p.instanceReader
  let all ← KeyLower.discover reader.procedure reader.instancesFrom entry
  KeyLower.selectInstances p ⟨reader.procedure,rfl⟩ (KeyLower.reusableBody p) all entry

structure RootReader where
  select : String → Result NamedGraph

structure RootReader.Body where
  proc : CheckedProc
  reuse : Thunk Bool
  callees : Thunk (Result (List ProcInstance))

def RootReader.cache (p : Checked) (q : CheckedProc) : Body :=
  ⟨q, Thunk.mk fun _ => KeyLower.reusableBody p q,
      Thunk.mk fun _ => do p.selectCallees (← q.calleesAt [])⟩

/-- All roots of a batch share source-body decisions and the lexical index.
    A parameterized callee still resolves its own substitution and dispatch. -/
def Checked.rootReader (p : Checked) : RootReader :=
  let bodies := p.indexByName (RootReader.cache p)
  let find := fun (n : String) => bodies[n]?.elim (.error s!"unknown procedure '{n}'") .ok
  let pick : KeyLower.SourceLookup p := ⟨fun n => (find n).map (·.proc), by
    funext n
    simp only [find,bodies,Checked.indexByName_eq,Checked.procedure]
    cases p.findProc? n <;> rfl⟩
  let reuse := fun (q : CheckedProc) => bodies[q.decl.name]?.any (·.reuse.get)
  let visit := fun roots => ProcInstance.reachableFromRoots roots fun inst => do
    let body ← find inst.name
    if inst.types.isEmpty then body.callees.get else p.selectCallees (← body.proc.calleesAt inst.types)
  ⟨fun entry => do
    let all ← KeyLower.discover pick.val visit entry
    KeyLower.selectInstances p pick reuse all entry⟩

def Checked.prepareRoots (p : Checked) : String → Result NamedGraph := p.rootReader.select

/-- All native roots in a link share one concrete instantiation and method resolution. -/
def Checked.specializeRoots (p : Checked) (roots : List String) : Result NamedGraph := do
  let entry :: rest := roots | return ({p with procs := []},[])
  let reader := p.instanceReader
  for name in roots do
    let d ← reader.procedure name
    unless d.decl.params.isEmpty do throw s!"'{name}' requires concrete type arguments"
  let all ← reader.instancesFrom (roots.map fun n => ⟨n,[]⟩)
  KeyLower.selectInstances p ⟨reader.procedure,rfl⟩ (KeyLower.reusableBody p) all entry rest

/-- A source graph keeps its own names. Specialization assigns private symbols
    and keeps the source instances available to diagnostic clients. -/
def Checked.reachable (p : Checked) (entry : String) : Result Checked :=
  (p.reachableNamed entry).map Prod.fst

end Vive.Core
